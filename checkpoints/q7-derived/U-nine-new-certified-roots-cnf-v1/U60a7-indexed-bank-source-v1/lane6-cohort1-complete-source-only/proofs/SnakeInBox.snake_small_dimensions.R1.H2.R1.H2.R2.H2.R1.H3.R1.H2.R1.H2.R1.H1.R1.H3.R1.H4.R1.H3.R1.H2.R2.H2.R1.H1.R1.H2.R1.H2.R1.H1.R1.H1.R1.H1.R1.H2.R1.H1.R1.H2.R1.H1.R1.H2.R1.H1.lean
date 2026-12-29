import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x6f5c0aa0440120074010005, 0x6f5c0aa04401a80b4010005, 0xa403c01c20d906a02640e00680308124010005, 0x16005, 0xb401a005, 0x11401a005, 0x290068024811801a005, 0x6f5c0a002d014808001c005, 0x1bd70340184092046018008001c005, 0x26005, 0x11402a005, 0x37ae055024809003a005, 0x6f5c0c204f01680a403e005, 0x46005, 0x2a001c80a404a005, 0x3280a404a005, 0x94019c09203701a80c0052005, 0x3481a1309402d816806803380c0052005, 0x5200ca0580280124052005, 0x2a812408a005, 0x32812408a005, 0x32815408a005, 0xd8507201d00d8044019408a005, 0x2900670308154092005, 0x2900680308154092005, 0x9702900650308160092005, 0xd6305201a20680338160092005, 0x5200f20680328184092005, 0x1b66d8585200f206a0328184092005, 0x1b0a0a4036419009903401580a0005, 0x34018c0b0053028012c08e046022010e006, 0x10e831814c096047022010e006, 0x110031814c096047022010e006, 0x114831814c096047022010e006, 0x6f5c0c204f0178080018008, 0xdebe84811e0870280080018008, 0x5200d00610248118088008, 0x5200d006102b8124088008, 0x5200d006102c012408c008, 0x290110048014009, 0x6f5c0c205c01e007402800c, 0x11a00d, 0x13c03e00f, 0x17c03e00f, 0x37afa9bd0908b41e00e006402e011008704001c00c806102c00e4052018, 0x1a3e0cc036017008804380e4052018, 0xcf304001b00c105c02d415a0a9050021c080018, 0x1a9c0600260080018, 0x1a9c0640260090018, 0x6bd33cc19805c02641100870308164092018, 0x35419a0c405c028013208f044021c098018, 0x1d80e406c034019a0c805c02c0140099047821c098018, 0x35418c0b80530280132096047022010e018, 0x4620d806802e01600a004c823010e018, 0x1b00c605c029814009904b023810e018, 0xd406601d00d805c02c01520a4050026410e018, 0xd806b833c1700a6050026410e018, 0x11883601700b5050026410e018, 0x8b41ae0d505c026410e018, 0xcf306601c20d505c026410e018, 0x8b41c20d505c026410e018, 0x10007c83a01ca0d505c026410e018, 0x67983300d806a82e010e018, 0x6630130018, 0x6798130018, 0x3e41e60e806a82e0132018, 0x492018, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x4c8164072019, 0x25c1240380072019, 0x920132019, 0x1a9acdd00e803c01c, 0x679813801c, 0x3e810407a01d, 0x3534248070030007a01d, 0xcf3028813c01e, 0xcdd663413c01e, 0x37afa9b15003c011e08703080b4052020, 0xb0038010006102f01600a0020, 0x1a9acdd0184074021, 0x19e805102600c2021, 0x67980c2021, 0xcf466ec144022, 0x6f5c0e806c0340194088024, 0x5481a4052025, 0x14a025, 0x5c02a410e028, 0x5480e4062029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x6f5c0f206c032811006a029, 0xbc02000f206802c015406a029, 0x2080e406e029, 0x3c80e406e029, 0x3c8104072029, 0x25c07001e4072029, 0x2900790308124088029, 0x290079030812408c029, 0x290067030815c092029, 0x348194092029, 0x34819c092029, 0x36cdb0b03501a4092029, 0x54829c14a029, 0x7482a414a029, 0x7482a414e029, 0x7482c4152029, 0x960152029, 0x68f84901a807403941c00b8054821c07202c, 0xc805882a407402c, 0x684815802c, 0x6a6815802c, 0x4ba02c, 0xd4d09203500e807283801700a904380e807202e, 0x684815c02e, 0x6a6815c02e, 0x3727a9c0d403941900b8054821c0f007002400e806c034, 0x347c1a807403941700b0054821c06c034, 0x1a4005b02d006c034, 0xd20684c168034, 0x68f8168034, 0xd4d6900168034, 0x4ca034, 0x3e81d40ca035, 0xd20684c16c036, 0x68f816c036, 0xd4d690016c036, 0x25c1240380072037, 0xdeb83c01900b8038019c074038, 0x12e05e010007903281600aa038, 0x1a3e0d403a01600a9052021c082039, 0x3539a3e12406a01d00e507003201800b0054821c090039, 0x9640d2039, 0x347e0f006001c008003a, 0x1a9cd1f832009003a, 0x1b0a0e703b81940c604f815809c03a, 0xd85033809c03a, 0xdeb83c01980c805c02a410e03a, 0x6a6b47e03a, 0x6a7348203a, 0x17a03d, 0x1a9c0640300090040, 0x7002000c105a8274132040, 0x2000f907403601aa0c105a82b4140040, 0x7001820be05e02e0140040, 0x7001fe0c105e02e0140040, 0x6a6838010005e02e0140040, 0x4900e507002a414a040, 0x6a68180040, 0x26412e09201c0040, 0x3e41e6041, 0x18a045, 0x33813c092047, 0x1dc0ce047, 0x18e047, 0x6a68190048, 0x1840a2049, 0x3081640aa049, 0x6b1c3f00f007083541700a903801840b2049, 0x3c81840b2049, 0x35e80d606a01840b2049, 0x2c4152049, 0x11683b01c80d006683201600a0046022010e04c, 0xe603b01b80d0066831011804c, 0xe607101d60d0066832011804c, 0x7301d80dc066832818804c, 0x96419a04d, 0x1ac60e703841a00ca063027c11c04e, 0xd646a6c19c04e, 0x35e80e106c82640ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x3c81840b2055, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x6c281ac056, 0x5e010007903b01d00d0058, 0x1ba05d, 0x1be05f, 0xdebe6e84620e0068028011c061, 0x7002000e106082f8170061, 0x9241c2061, 0x9741c2061, 0xf007581c00cc064, 0x1fc0fc07801c00cc064, 0x1b0b07801c00cc064, 0x2c40e0064, 0xd9c6c2c1c8064, 0xce065, 0x1ca065, 0x1b66d9b83940d4066, 0x36160f807801e00e0066, 0x358e0f807801e00e0067, 0x366e0f807801e00e0067, 0x1ac707803900e0067, 0xe6067, 0x1ce067, 0x1d2069, 0xd8583c00e006b, 0x1da06d, 0x6b1c1e40f007482a40f0070, 0x36ca0f807903c00f0070, 0x1b0b07c83a4152070, 0x1b0b0808384182070, 0x36ca10107c83c81c2070, 0x1b0b07803981c8070, 0x6c2c1f20f707a83c01da070, 0xd8583cc1e0070, 0x1b0b07f03f01e0070, 0xd9cec2c1e0070, 0x6d9c1e0070, 0x6e481e0070, 0x6d9b616073, 0x1ea075, 0x1b9307e03e00f8078, 0x1b930808384182078, 0xdc983e01e6078, 0x1b9307f03f01f0078, 0x11183841a00b00470230110087, 0x76034019a0bc05802b815a0a70520280110087, 0x2a4112087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x33c11e087, 0x5b826412e087, 0x6b826412e087, 0x6b82dc12e087, 0x43a0c6053027c132087, 0x19e6118088c44221d07c83a01ce0d806a83181700ad0530280132087, 0x1108278138087, 0x146087, 0x6a01d00b805782a4148087, 0x5782a414e087, 0x5b82a414e087, 0x7382a414e087, 0x31c14e087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x8a41a00b00500238118088, 0x114833c19a0ad054828011c088, 0xd403a01700b00548298148088, 0x8841b80bc050027412808c, 0x9703580bc05682a814808c, 0x11e08d, 0x33413a08d, 0x33415a08d, 0x6e833419608d, 0x8a01bc0c105b827c12c08e, 0x6a8274132095, 0x492098, 0x28413a099, 0x28413e099, 0x304142099, 0x384142099, 0xd4d66e8142099, 0xfc04001f20e806a82e016a099, 0xfc04001f20e80728354170099, 0x3f00f90798384182099, 0x6c835c1aa099, 0x7083641aa099, 0x7c83841b2099, 0x679813c09c, 0x5e82d415a09d, 0x7e82f415a09d, 0x70837419a09d, 0x7f830417e09f, 0x37c17e09f, 0xf004001c20de06e03601a00a0, 0xcdd66341820a1, 0x67981820a1, 0x8a41f20f207503a41520a2, 0x4580f207503981c80a2, 0xd6039419a0bc05802b41540a4, 0x8b01e80ec07403941880a4, 0x8b02020fd07403941880a4, 0x4900e507003001520a5, 0x1a407202d01580a5, 0x7682f415a0a5, 0x150039416a0a5, 0x3b41ca0a5, 0x3d41ca0a5, 0x7c83a41ca0a9, 0x6a815c0ab, 0x4ba0ac, 0x6082f416a0ad, 0x76839419a0ad, 0x3dc0fe07803bc1cc0ae, 0x6082fc16e0af, 0x7e830417a0b5, 0xfc04001fe0f907403601ae0b8, 0xfc03f41f20e807283841b00b8, 0xfc04001fe0f9074039c1b00b8, 0x7e01f20f607a03a01b00b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3fc1ee0bf, 0x1c407203501900c5, 0x72835419a0c5, 0x3a41ce0c7, 0x72819c0cb, 0x1d60cb, 0x34419e0cd, 0x3841a20cd, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7c83641ae0d5, 0x7c83d41ca0d5, 0x7e83e41ea0d5, 0x7c83dc1ce0d7, 0x3fc1ee0df, 0x3b41d20e5, 0x4420fe07c83d41e40e5, 0x3f41ea0ed, 0x1ea0f3, 0x1ee0f3, 0x37ae129, 0x37ae149, 0x37ae161, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4581a5, 0x4581ab, 0x4581ad, 0x4461c1, 0x4581c1, 0x4421c5, 0x4601c5, 0x4521c9, 0x4421cb, 0x4421cd, 0x4601cd, 0x4521cf, 0x4461e1, 0x4601e1, 0x4521ef, 0x4581f9, 0x4601f9, 0x9944ba259, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x1900a104c8120074018, 0x37afb0a11603c01cc0e406c035c1700a9053028013208e04381a00c204901d00c0040018, 0xdebec2b42408f04381a00ce05002480e8040008, 0x347c1a807403941700b0054821c072019, 0x35e80f906c82640ac054, 0xdeb83c01900b8054821c0e203a, 0x6d942020f907903c0182070, 0x1f00f003c01c00cc064, 0x4041f20f007081c00cc064, 0x15009901ca0d505e02e016a0a004c8258110018, 0x6f5f6159e6070835019a0b8058028013208804381a00ce04901d00a4048018, 0xdeb83c01900b8054821c0c003a, 0x46010007c83c01c80d806a83181700a904381c00cc064, 0x8c02000f907903a81d00e406c031c1700a2, 0xdb283c81e008103c81c80e0061, 0x1bd7d4d69001c00c805c02a413008703080e8040019, 0x5200ca0500248118052005, 0xd85679845221d0a403341600a6050026411c08804381a00c205802b8124074008, 0x37afaf4d4de8f85400f007383341900b8053028013208804381e40ca06102c8130052018, 0xd7a6b1f47c17804c825c10e08003c81940b0029, 0x23007c83d81d00e706c03181700a6, 0x1bd707803801900b8054821c0cc03a, 0x1bd7d4d690347c0f006402e01520a604c821c0e006703080e4040019]
def ts : List Step := [⟨0x1bd7d856a681e00e006402e01520a604c821c0f003a,77,0x96009c013c04880df01b800a809c00b7015404f8090004c00ec04cc0160024001805580aa800a001000980a4009f026202340a88040007005b001d003c01d0007c05880b502da00a4002800b01e802ac04700d901940224038005c014201a002d8019014005100b00162020a01100c0805400ae05840b180ed001e00000478085030005d8048016502ce05a006c0170⟩, ⟨0xdebea681e00e006402e01520a604c821c0f003a,37,0x7e00bc047404c00f701a0031c06080d702d20608022018101c4057c038005b01e8021406000c20300023c02a005702c2058c048016502ce05a006c017001da003c0000176⟩, ⟨0x6c2b3cc14806683201700ad054828013208e04381a00ac0540280138074018,8,0x29403d8020008d003e02c400000e2⟩, ⟨0x6f5f5340f007003201700a904c821c0f003a,65,0x3002de05c406380d502d405a40c20024000c048803a809a008801f803f8099008c0048043808300f001b003700f001de03900c1810500520014005814301e8023806000c2011201c002e008500a8015c0b08163012005940b3816801b005c0076800f014201a002d8019014005d80a20000030005800b1008f⟩, ⟨0x6f5f535a4007003201700a904c021c0c203a,12,0x2f4010802a005702c2058c076800f000005800b1008f⟩, ⟨0x1bd7d4d03c01c00c805c02a410e03a,54,0x58001c006c008007380f001f800940418122013e001c031806500ce01980520048030a04140c300190142058802a00a0011e03880008029000a002c0a2008e00ae05840b1809002ca059c0b400d801da003c0000176018003080448085030005c0038005b⟩, ⟨0x37ae0f007003201700a904c821c074019,55,0x57405c8107026a03980b88103015a02c0045009d003201e80140079019c03180248046008a011c0240029000a002c0a200f4011c036402b816102c602400b2816702d00360076800f000005d806000c201120214038005b019006000b500d502cc05900c38170⟩, ⟨0xd1f09201ca0e00548294072029,6,0x3e805e023a02600af8070⟩, ⟨0x6f5f591a9b0d403a01ca0e006683201700b0054826410e06102400e8072018,33,0xe10248048c09a812200fa02b4042005d0048020803b80f001dc03dc0c48056000c05800388162011005ac04580e20052016c0078005001600000b28044⟩, ⟨0x37ae0f007003201700a904c821c0f003a,40,0x232035808d012c02e2057009d003f026200f00b780b001680064034018a019c0318000005b028803d0047016702d003600bb008501800308064018002d403540b30164030e05c00220188⟩, ⟨0xdebea6c54026407803941c00cd06402e0148099044021c10007903801900c204801d00e4052018,30,0x930121012a045c0a8814f029c00b805900b002e8039c091808200fa0588049016b011605940b3816801b003000b2006400be018c0910065⟩, ⟨0x1bd707803801900b8054826410e03a,61,0xec02040404011003a00dc046006d80e6016c02b4084803c01d0027804e809f013802c005a006700cc029000c80680318049004c015e024405e40320065031601100c400e2000200000af8144028c02380b3816801b005d806100c901120214038005b019006000b500d502cc05900c38170⟩, ⟨0xd63892035014807803801900b8054821c0e006703080e8072019,37,0x114012804e40b00171016002d003d80810114006403400f302dc048803c80ce018c01280230045008e0120000005b01b202400b2816702d0036006000c2019005a806a8166⟩, ⟨0x1a40d0989201ca0e00548294072029,6,0x3e005e023a02600af8070⟩, ⟨0x1ac7d2006a02500f0070035c1aa0b8054826010e078038019c072018,40,0x128044c0b88122006202100310013010203c007b8139019c0318071016502ce05a006c005702c2058c076800f00000300061008900e001700b500d502cc01040c7816000840400064005b⟩, ⟨0xdeb83c01c00c805c02a410e03a,64,0x1fc0144011802d017003a4078000900a4027c0298081006201d403380a402f2018c0320065032002c005a001900d002840b00032008201080c700550200063406a816a02cc05900c3808501920600071000102be01c002d81430288051407a005702c2058c048016502ce05a006c017001da003c0000176⟩, ⟨0xdebee4f615a9ad2008a444221d07903a41b80d806a834019a0c805c02a414c0a004c821c0f006503080e8048018,48,0xfc020006e010d00b0043808a8074019a03e0054800e006a03fc07d808d006c0430028003a01d003a805a809f004e05ec00b00c301da0388014800f000a002c0000144015601c002d80a6014202800b00162011e05480ab00cb⟩, ⟨0x4520f207803a41520a203c01c00cc064,3,0x4540b900bd⟩, ⟨0x6c2c1e00e905481e00e0066,2,0x6800c5⟩, ⟨0x6f5f5340f207803a41aa0c805c02a414c09904381e00cc03a,30,0xc900110328064c076800000b60364048016502ce05a006c0170026c04100850137011c05200a50147007a05800b1008f009602ec0c88176⟩, ⟨0xdebec2b53422110e87201d00dc06c03541a00cd06402e01600a6052828013208804381a00ca06102600e8052018,32,0x23801d007c000e006a03fc07d808d006c0430028003a01d003a805a809f004e05ec00c00c301da00a40078005001600000a200a1014005800b1008f⟩, ⟨0x8c01e40f007403841aa0b8054826410e07803801980c8018,8,0x2ee05e001f817302e402f4076810a⟩, ⟨0x37afa9a07903c01aa0c805c02a414c09904381e00cc03a,48,0x20c046c06900eb018a034c0b5009f032c05ec03480c3032e03dc0ca8154029805240a3814a029005700a6803d026e00f8085000001c4051007a00ab00e0016c0b80136011c041002580bb0322029805080a002ec05800b1008f⟩, ⟨0x5201e00e906a02a40f00700330184092005,4,0x16200680ca00cb⟩, ⟨0x1bd7cf303c01d00e106a03341900b8058029413208703c01c00cc06102a8130092029,31,0x50005400be026004f408f812e025a04480ae815a02ae054c01b81730216043c07d8172009a005000680a20000051009b0104009602ec050805a⟩, ⟨0x1bd7cf303c01c20d406683201700a9053026410e07803801980c2049,37,0x17f0278053004f80a50066034c002017b00280310062806b019802fc0b480b1033403dc0cc80e20052003c002800b0000051007a00ab00e0016c0b400d8009602ec05300a1⟩, ⟨0xdebea681e00c805c02a414c09904381e00cc03a,19,0x264084009b01bc05700cc003e0336023806c8170009602ec0c88176014005800b1008f⟩, ⟨0x37af9e607903c01d00e6070835419a0c605c02a413208e04381e00e0066030812405e020,34,0x9a00ac0146045807600240028030c07d802b032e03d40ac014c029405200ae003d007c03b4071002900b6003c002800b0000051009b0104009602ec05300a1⟩, ⟨0x37af9e607803a01c20cd05c02a4148099047021c0f007003301840aa049,28,0x292038001c80fb021601340b9000200b2005000a801a01440388014805b001e00140058000028803d009b0104009602ec05300a1⟩, ⟨0x1b0b07803980e0066,5,0xc401a603300b480d8⟩, ⟨0x6f5f5340f006402e015209904381e00cc03a,38,0x2180de033a02c40cf819e00f001b003700f201e203bc072019c00b6023806c804b01760644050005400ae05840b1809002ca059c0b400d802e003b4007800002ec05800b1008f⟩, ⟨0x6f5f615a1211607303940f007483541900b805482981320870338124074020,35,0x2a809f0131026605b001d00b502da00a40078005001602ac0380104009602ec05080ca00d4017004280ae00d0016c00c8176028800000b400d802e004dc0470191⟩, ⟨0x1bd7d4d03c01d20d506402e01520a604c821c0f003a,37,0xc701a005a40d0805400ae05840b1809002ca059c076800f02c4052c0aa8156029000bc05700680032051000000a002d0036002580bb032205d804281a002e0023c02d80e2⟩, ⟨0x6f5f615a1211607303940f006a83201700a905302941320870338124074020,35,0x2a808f0131026605b001d00b502da00a40078005001602ac0380104009602ec05080ca00d4017004280ae00d0016c00c8176028800000b400d802e004dc0470191⟩, ⟨0x1bd7d4d03c81e00d506402e01520a604c821c0f003a,48,0x20e034806380c101ae05a80b481a301ee068807a005400ae05840b1809002ca059c076800f02c40298061014b02aa05580a4015d029800bc05700680032051000000a002d0036002580bb032205d804281a002e0023c02d80e2⟩, ⟨0xdebea681e40f006402e01520a604c821c0f003a,35,0x358094012901a4034006380c101ae05a80b480af01620690061015d029800bc05700680032051000000a002d0036002580bb032205d804281a002e0023c02d80e2⟩, ⟨0x6f5f5340f006402e01520a604c821c0f003a,52,0x34205d409580de01aa05080a081a5011c0364082005400ae05840b1809002ca059c076800f014c05800b1006a0020057c038014b02aa05580a4015d029800bc05700680032051000000a002d0036002580bb032205d804281a002e0023c02d80e2⟩, ⟨0x37afa9a07803201700a904c821c0f003a,76,0x11803f406b01250224049c0880111012e02e806e807e01d8009004c801201f600ac043808300f003d4036006e01e003c807780e4034c05640a8015b02b005240a50148005e02b802e001900d0021406501a0014c0150050008f01c400a402d80050016050c0a200f401b2015c0b08163012005940b3816801b005c0076800f000004d80470104009602ec0c88176⟩, ⟨0xd8583e41e00e807383841aa0b804c821c0e0018,10,0x9d80d6025a04a80ae003e021603480b500d5⟩, ⟨0x1b0b11804001f20f007403901b80d806a034019a0c805c02300e004c,8,0x1a802a0097012d026005740ab8153⟩, ⟨0x6f5f47c0f006402e015209904381e00cc03a,48,0x601f4039003b006e06a408780fb009a05800b100ab00e004d804701040216034806201690198000800b80b00350067c06700cf02d4035402580bb02ec06440b400d8002202fc0b30164034e05c0014805b001e00140058000⟩, ⟨0x37ae0f006402e015209904381e00cc03a,27,0x28800d808b035402c00d4019f017e00000a2016502ce05a006c00bc009602ec0c88176019e05a806700d502cc05c00b201a7⟩, ⟨0x1bd707803201700a904c821c0f003a,46,0x4900ba010e04bc09f811f025c04b40ae8150029805240a4002f01160064058003f0180032004280c20356034808580ce019e03540b5016602c8069c00000e200b6051007a016502ce05a006c0170009602ec0c88176⟩, ⟨0x1a9a0a403c01c20d506683201700b0053026411008703c81c00d00660308130074029,28,0x16a03a00be0021028e052801a003d013e027005f816000ce0198052001d02c4028004780010052003c002800b0000041002580bb⟩, ⟨0x37ae2a007803a41c20d506683201700b0053029013208804381e40e00660308130074029,53,0x7d00c0043407c80cd00e602700860121006a014801a00e301ca03e801c005602fc05800be8162011604c800f01790188067c05f80da019803540b5016902cc05900d6814f029c00f80850000028805180b2816702d0036009b00bc0208012c05d80cb⟩, ⟨0x2900f006a01e40e00680330184092005,4,0x16202fc00d001d⟩, ⟨0x37ae0f007483201700a904c821c0cc03a,63,0x24c0a880d1014e03ec049007d019a0134032006100b00008043001102f203100598017016402fc06d00cc01aa05a80b48160016005980b10164011602800d781ae00da01bc03700cb01c400a40078005001600000af8144028c02ac038005b02ca059c0b400d802e004d804700bc02ec04100c881ac⟩]
def os : List (Nat × Nat) := [(386,0x1bd7d856a681e00e006402e01520a604c821c0f003a), (387,0xdebea681e00e006402e01520a604c821c0f003a), (388,0x6c2b3cc14806683201700ad054828013208e04381a00ac0540280138074018), (389,0x6f5f5340f007003201700a904c821c0f003a), (390,0x6f5f535a4007003201700a904c021c0c203a), (391,0x1bd7d4d03c01c00c805c02a410e03a), (392,0x37ae0f007003201700a904c821c074019), (393,0xd1f09201ca0e00548294072029), (394,0x6f5f591a9b0d403a01ca0e006683201700b0054826410e06102400e8072018), (395,0x37ae0f007003201700a904c821c0f003a), (396,0xdebea6c54026407803941c00cd06402e0148099044021c10007903801900c204801d00e4052018), (397,0x1bd707803801900b8054826410e03a), (398,0xd63892035014807803801900b8054821c0e006703080e8072019), (399,0x1a40d0989201ca0e00548294072029), (400,0x1ac7d2006a02500f0070035c1aa0b8054826010e078038019c072018), (401,0xdeb83c01c00c805c02a410e03a), (402,0xdebee4f615a9ad2008a444221d07903a41b80d806a834019a0c805c02a414c0a004c821c0f006503080e8048018), (403,0x4520f207803a41520a203c01c00cc064), (404,0x6c2c1e00e905481e00e0066), (405,0x6f5f5340f207803a41aa0c805c02a414c09904381e00cc03a), (406,0xdebec2b53422110e87201d00dc06c03541a00cd06402e01600a6052828013208804381a00ca06102600e8052018), (407,0x8c01e40f007403841aa0b8054826410e07803801980c8018), (408,0x37afa9a07903c01aa0c805c02a414c09904381e00cc03a), (409,0x5201e00e906a02a40f00700330184092005), (410,0x1bd7cf303c01d00e106a03341900b8058029413208703c01c00cc06102a8130092029), (411,0x1bd7cf303c01c20d406683201700a9053026410e07803801980c2049), (412,0xdebea681e00c805c02a414c09904381e00cc03a), (413,0x37af9e607903c01d00e6070835419a0c605c02a413208e04381e00e0066030812405e020), (414,0x37af9e607803a01c20cd05c02a4148099047021c0f007003301840aa049), (415,0x1b0b07803980e0066), (416,0x6f5f5340f006402e015209904381e00cc03a), (417,0x6f5f615a1211607303940f007483541900b805482981320870338124074020), (418,0x1bd7d4d03c01d20d506402e01520a604c821c0f003a), (419,0x6f5f615a1211607303940f006a83201700a905302941320870338124074020), (420,0x1bd7d4d03c81e00d506402e01520a604c821c0f003a), (421,0xdebea681e40f006402e01520a604c821c0f003a), (422,0x6f5f5340f006402e01520a604c821c0f003a), (423,0x37afa9a07803201700a904c821c0f003a), (424,0xd8583e41e00e807383841aa0b804c821c0e0018), (425,0x1b0b11804001f20f007403901b80d806a034019a0c805c02300e004c), (426,0x6f5f47c0f006402e015209904381e00cc03a), (427,0x37ae0f006402e015209904381e00cc03a), (428,0x1bd707803201700a904c821c0f003a), (429,0x1a9a0a403c01c20d506683201700b0053026411008703c81c00d00660308130074029), (430,0x37ae2a007803a41c20d506683201700b0053029013208804381e40e00660308130074029), (431,0x2900f006a01e40e00680330184092005), (432,0x37ae0f007483201700a904c821c0cc03a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 386 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2bf95f8afa57b2b915bcadc5632b11568a8654229c14d8a6052b288143c82440f1ea8df464230517f8bdc4f82730f787b43d81eb0e106e036e1b40d906c035e19c0cd865c32c1620a6052c24011e089842c2060b604e026413009304902440ec070037018005e02b else (if page<2 then 0x5e62f2d794bc85b22d856c0b14589ab3d4b4a5752b288543ea08502a80d4009fe4da26c93629ac4d426993089784b2258d2bc95d4ae256d2b295147d22310ec8654151fdcfe87d63db9d98e6c7353899c3cde26d736a99cccca61b3099830c125bc2db96c0b5e585 else 0x8cec6723351908c7460a2fb0be85cc24a10508083cc1d20dd06c832c175faafbe7c5bd45e68f2d786bb71d6ceb4759bab9d4ae9e742ba11ce4e6b71c3781bbedcf6e33711b84dba6d3b5f9acece7672b37994aca164cb2018eac6a632310584ec15605302580ebe7)) else (if page<5 then (if page<4 then 0xaa953e69d34e0a69d3269854b9a36515e89541ba0d5062829411a08502e8153fd9f64fa67cf3e29f0cf5a7a53d19e74eca75539c9994cc664d31a9884c2a5a92d39684b3e59d2cc9644b1a54f27d928493646d22190747ce3e31ef8f747b63b51d58e946fa3771b2 else 0xc6c634b16f8a2c4de263125869c3461970c585dc2d60db02d807bf1defaf797bbbdd5edef6d7b4bc75d82ebd750ba2dd06e7572fb6a5b4ed9d6c8b62db0ed656b0b5559f2ce1661b30593ec7f63db11d872c35606b0057f2bf75f3af75796b9b5cbae5570ab835c0) else (if page<6 then 0xed6f69fb4dd8dec3f5f3af3d66eb07577aabd4ce81f3db9d1cc2dd96eb7743b2ed8fec4f625b10d86ec33617b0ad83ec1b60bb04d786bbf5c3ae0d63eadf569a8cd446a134fda7ad3869b34d3a67d1ee8df44ba21d10687f43da1dd0e68273b999dca4e457229909 else 0x3b61dae))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6938 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6938 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6938 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6938 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6938 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 43, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6938 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 363) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6938 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6938) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.u60Canonical65362) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg363 : ∀ k : Fin 2, 6938 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 6989 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (363+k.val)-6938) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 365) : 6938 ≤ seedRef (i) ∧ seedRef (i) < 6989 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6938) := by
  have h := origin1Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6938 ≤ i) (hi : i < 6989) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-6938) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6938+(i-6938)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-6938) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg365 : ∀ k : Fin 3, 7054 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 7111 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (365+k.val)-7054) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 368) : 7054 ≤ seedRef (i) ∧ seedRef (i) < 7111 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-7054) := by
  have h := origin3Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7054 ≤ i) (hi : i < 7111) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-7054) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 7054+(i-7054)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-7054) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg368 : ∀ k : Fin 1, 7336 ≤ seedRef (368+k.val) ∧ seedRef (368+k.val) < 7392 ∧ seedMask (368+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (368+k.val)-7336) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 368 ≤ i) (hi : i < 369) : 7336 ≤ seedRef (i) ∧ seedRef (i) < 7392 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-7336) := by
  have h := origin8Pg368 ⟨i-368,by omega⟩
  rw [show 368+(i-368)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7336 ≤ i) (hi : i < 7392) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-7336) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 7336+(i-7336)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-7336) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg369 : ∀ k : Fin 3, 7392 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 7448 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (369+k.val)-7392) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 372) : 7392 ≤ seedRef (i) ∧ seedRef (i) < 7448 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-7392) := by
  have h := origin9Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7392 ≤ i) (hi : i < 7448) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-7392) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 7392+(i-7392)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-7392) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg372 : ∀ k : Fin 7, 7496 ≤ seedRef (372+k.val) ∧ seedRef (372+k.val) < 7550 ∧ seedMask (372+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (372+k.val)-7496) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 372 ≤ i) (hi : i < 379) : 7496 ≤ seedRef (i) ∧ seedRef (i) < 7550 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-7496) := by
  have h := origin11Pg372 ⟨i-372,by omega⟩
  rw [show 372+(i-372)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7496 ≤ i) (hi : i < 7550) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh11) (i-7496) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 7496+(i-7496)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25FreshAt11 (i-7496) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg379 : ∀ k : Fin 7, 7550 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 7601 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (379+k.val)-7550) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 386) : 7550 ≤ seedRef (i) ∧ seedRef (i) < 7601 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-7550) := by
  have h := origin12Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7550 ≤ i) (hi : i < 7601) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (i-7550) := by
  simpa only [show 7550+(i-7550)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25FreshAt12 (i-7550) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7601, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs368 : i < 368
  · by_cases hs363 : i < 363
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs365 : i < 365
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs372 : i < 372
    · by_cases hs369 : i < 369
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
    · by_cases hs379 : i < 379
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25State13]
  by_cases h : i<7601
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7601 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7601) hj
    change Sat f (wantedMask (i-7601))
    rw [q]
    exact outGood f good _ hj
