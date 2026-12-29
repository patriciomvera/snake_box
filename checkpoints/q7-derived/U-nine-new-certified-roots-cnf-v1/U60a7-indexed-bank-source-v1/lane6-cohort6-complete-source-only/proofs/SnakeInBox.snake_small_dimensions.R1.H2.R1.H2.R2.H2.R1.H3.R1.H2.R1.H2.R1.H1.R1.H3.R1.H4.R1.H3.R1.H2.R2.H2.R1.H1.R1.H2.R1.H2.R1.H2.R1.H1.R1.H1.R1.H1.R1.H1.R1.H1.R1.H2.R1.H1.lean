import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0x342a0b401d80a4032005, 0x5200f20710328124032005, 0x6f5c1300790328154032005, 0x19e905600ec052005, 0x2a812408a005, 0x2b806402e007, 0x1b80bc04e007, 0x67a73760ae01d80c0052007, 0x2b812408e007, 0x8c02600b00380100064028008, 0x33d39bb10e84a016e0a905382880d003b01c00a402a008, 0x8c02600b0038010006402c008, 0x8c445a1b607f839c1a00c105c02a414009804402180f206502c00ec040008, 0x6d9b61614803501980b00550280124052008, 0x5200d00580248118088008, 0xa401a00ce05702a8124088008, 0x5200e206802c0124088008, 0x5200d0055028012408c008, 0x5200d0058028012408c008, 0x5200d005802a8134092008, 0x5200d006502c0134092008, 0x5200d005702a813c092008, 0xa401c40d006702c015c092008, 0x35e9a9b0a403f41c20dd0340160092008, 0x290110048014009, 0x198e0248048014009, 0xec032009, 0x112009, 0x7600b, 0x12c07883b419a03c01800b404800c, 0xa200d, 0x67a425c0ae01d80c004c00e, 0x25c0ae03700ec05e00e, 0x4200f, 0xa200f, 0x37ae06502c014009203801800a4040012, 0x76013, 0x9a02d00e803c01c00d4064014, 0x5500e805c02c0154088014, 0x2a80d4032015, 0x4d80ec03e01c00dc064016, 0x2b80dc032017, 0x4c0218076018, 0x2000e106e03601a00b8058028814009904402180c0018, 0x6d982000f1072034019e0b805802a41440a004c82180e0018, 0x3e20d005c02c01440a004c822010c018, 0x1ac7d4e66ec2300d606a02d01440980148088040019, 0x8c02600f205501a80a4040019, 0x8c02600ae05501d80e0040019, 0x1ac708c03841b20c901d80e0040019, 0x1c80dc052019, 0x3c80e4052019, 0x28009902080ec052019, 0x3c80e406e019, 0x608104072019, 0x25c1240180072019, 0x259080024c072019, 0x2800790388104076019, 0x5200d006702b8140092019, 0x2c8154092019, 0x2c815c092019, 0xd7a6a6c29010007f83c41c20d806802c01520a2050022010c0700340180092019, 0xd7a6a6c2900d606701a0092019, 0x1af4d4d85201fe0e106f81a0092019, 0x3c81640aa019, 0x3c81640ae019, 0x920132019, 0x50010004101f00f0070020, 0x4c0218082021, 0xa2021, 0x76023, 0x5480e4052025, 0x33d20ae038819c076026, 0x14e027, 0x1fc0f107403401820b8054828013008603c81c0092028, 0xf107403841820b805482200e0028, 0x6a01d00b80548298110028, 0x66ec4901a80728324170028, 0x4b2028, 0x26c07903380ec06e029, 0x69044b817804001e40e406a02b8154070029, 0x68542680b403c8194076029, 0x1a9b0b803c019c0cc04001c40ca029, 0x1a9cd2083200d2029, 0x7482a4112029, 0x960152029, 0x56021807602c, 0x4ba02c, 0x97006202d, 0xcdd82b807602e, 0x3881bc0ce02f, 0x82031, 0xa2031, 0x2040e2031, 0x76033, 0x342a1b40ca02f01700b20520270130034, 0x6854168034, 0x3c81d40aa035, 0x685416c036, 0x3c81dc0ae037, 0x6081e4082039, 0x7a03b, 0x7e03b, 0x3616055024811c08a03b, 0xcdd85200d0058027812408e03b, 0x64021809003b, 0x19bb079033809c03b, 0x19e905701c409e03b, 0xd8587802000de06c03400c003b, 0xd8581980c803b, 0x67a454012c05601c40ca03b, 0x1b0b04301c40d203b, 0xd603b, 0x6a6c3e010007883a01ca0d005482180e003b, 0x3727b0b07482a40e003b, 0x1b650f804001e40ee07403400e003b, 0xdb283c00e003b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x66e810c03b, 0xd85e7a010c03b, 0x6f5810c03b, 0x38414203b, 0x1b93080838418203b, 0xd8583e419203b, 0xdb283841a203b, 0x6e4c1d603b, 0x6e4c1e603b, 0xdc983f81f803b, 0x331e03b, 0x367203b, 0x36ce03b, 0x24808003f41e20e806803041700ad05001c00c0040, 0x8003fc1e20e807083601a00c105c01c00c0040, 0x10007e83841b00d506803041700a204402180c0040, 0x8003fc1f20e807083601a00c105482800c0040, 0x2480e004001fa0c105c02800c0040, 0x4900e505482940c0040, 0x2000e106e03601a00c105e02e00c0040, 0x9202000fd07083601aa0d006082e00c0040, 0x4900fd06082f40c0040, 0x7e83e41d00d806803041700a9051026410c040, 0x7002000c105f02e0140040, 0x1b9307c02040e2041, 0x960182041, 0x974182041, 0x328154092045, 0x18a045, 0x18e047, 0x14409a049, 0x14409e049, 0x1c40a2049, 0x3c81640aa049, 0x3c81640ae049, 0x14409804301e40b2049, 0x11687301d80dc066831011804c, 0x4420ec07203701a80d0066832011804c, 0xd646a6c19804c, 0x3881b40ca04d, 0x35e9a9b070837c0ac04e, 0xe703b81bc0d0067831811c04e, 0x1ce07f83c41c20d0067831811c04e, 0x5c01e008003881a00ce04f, 0x5c01e008003881b00d0050, 0x35e9ac707083640ac054, 0xdb3035010c054, 0x1aa055, 0xd7a6b1c1ac056, 0x510218100058, 0x35e9ac706b03500f2059, 0x1b2059, 0x1ba05d, 0x8b02000ff07883a81c20d805802a41440a004402180e0060, 0x11604001fc0f207883a01c20d806803241600a205002200e0060, 0x1fe0f907883a01c20d805c02800e0060, 0x8b42000f807083701a80d00640280130060, 0x4001fa0f907403841b00d506802e0140060, 0x4001fe0f907403841b00d706802e0140060, 0xf004001c20de06a8340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xd9c6c2c1c0060, 0xc105c02a410c061, 0xd9c6c2c1c8064, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0x1ce067, 0x6d9b6162a012e01e40d4069, 0x1d2069, 0x6d982000f106c03401820b8054826410c070, 0x4001e20ec07403401700a90530290110070, 0xd8588b02000fe07c83c81e20e807083601a00c105c02a4144070, 0x7c02000f10728334152070, 0x10007e83c41d00d506682d415a070, 0x23007903c41dc0ea0740384160070, 0x7c02000ff07883a019e070, 0x7c02000f107603a01a0070, 0x542070, 0xd403c41ce0b80548298110071, 0xa801e2071, 0xde06e4c1f0078, 0xd85828c0fc07c, 0x36160f907482a40fc07c, 0x6bd40fc07c, 0x6f041fc07e, 0x11683401600a20500248110086, 0x23106c03401820b80510264110086, 0x32c0d604f026012e086, 0x45a0d806802e01600a90510280132086, 0x8003e41e80e806c03401820b80548288132086, 0x10e828813e086, 0xd4d02e0152086, 0xd8502e0152086, 0x38c0e606b033818e086, 0x7181f20e6070836418e086, 0x3724086, 0x8b01d80e805e02e016e0ad0548290118088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x11a089, 0x11e089, 0x2a4132089, 0x324152089, 0x33415a08d, 0x12e093, 0x13a093, 0x36c0be05c02dc14c093, 0x166093, 0xdb03fc1ce0be05c02dc152096, 0x7583a40ff073835c19e096, 0x7601f00d906b0350190098, 0x492098, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0x7703900fc07283841ba0d0064831415209c, 0x7e83841ba09d, 0x12487001fa0f106082e016a0a0, 0x92438010006082f01700a0, 0x4601f808003fc1f20df06c02e01520a2, 0x5a82b41520a5, 0x7282d41520a5, 0x39418a0a5, 0x5b82bc1520a7, 0x7382dc1520a7, 0x39c18e0a7, 0x7201d00e106c032418c0a9, 0x36cdb0b07503a41920a9, 0x4ba0ac, 0x6082f416a0ad, 0x6082fc16e0af, 0x7f830417e0af, 0x15007c01e20e8070833c1820af, 0x1820b1, 0x7f830417e0b7, 0x3f41ba0bd, 0x8a02000ff07b03b81bc0be, 0x3fc1be0bf, 0x3fc1de0bf, 0x3fc1ee0bf, 0x1c407203501980c5, 0x7b83641ae0c7, 0x7083641aa0c9, 0x7083641ae0c9, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0xa803e010007e83c41d00cd, 0x7e83c41da0cd, 0x7f83841be0cf, 0x7f83c41de0cf, 0x7083641ae0d5, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x3f41da0dd, 0x3f41ea0dd, 0x3fc1de0df, 0x1b66d8583a81cc0e4, 0x36cda9b07f83c41de0e4, 0x5420f0, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae155, 0x37ae171, 0x37ae179, 0x442195, 0x45a195, 0x43a197, 0x4521a9, 0x4421b5, 0x43a1b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x45a1c5, 0x43a1c7, 0x4521c7, 0x45a1c7, 0x4521c9, 0x45a1c9, 0x4421cd, 0x43a1cf, 0x4521cf, 0x4421d3, 0x43a1d7, 0x45a1d9, 0x4421dd, 0x45a1dd, 0x4381e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4581f9, 0x542259, 0x34299e9, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x6a702000fd07403601a00c906082e01440a00430180080018, 0xdc9892038010007f03e01820b805002040e2060, 0xc105c02a410c03a, 0x1fe0df06c03041700a904301a0092040, 0xd6388c43ac0f606f03601a00c105c028814008804301e4076037]
def ts : List Step := [⟨0x1fe0e906c03041700a904301c40d0040,55,0x4c04b809d0146038006f815b00d6018c0360102020e041807f8091026a050409f8148028a0518036815a02a4035803d00820198049803e015000f601f403f00800170021405c815600ee033403c00790134006803500fb010c035c04080da0108009400e8159⟩, ⟨0xff07483601820b805482180e2068,38,0x8b80b70154052004e00d100aa02ac015804f012400e8049815c00ee01a806680fb02a4035804300810198033803c0079024a01f003e807e01b4020005c0085017205640ab00d7⟩, ⟨0xff07c83601820b80548264110086,20,0x16e03cc0a4014e01a2034c08080cc00f001e403e807e01b4020005c0085017205640ab00d7⟩, ⟨0x36160c104c02180d0057028012408203b,13,0x6e004800ec01e8037008a00ac012812600f801700278093⟩, ⟨0xff07c83601820b805482180e2068,25,0x15e01c0057c04d006a015401fc05a008a02a40358067007800f201f403f00da010002e004280b902b2055806b815d⟩, ⟨0xff06c03041700a904c822010c040,21,0x105016e02440a4013401a2034c08080cc00f001e403e807e01b4020005c0085017205640ab00d7⟩, ⟨0x1b0bd6383fc1bc0d806082e011008603c818008003b,22,0x31815b0204041c0488135028205200a2806d019801e003c815000f601f403f00da010002e00428156⟩, ⟨0x1fe0d806082e015208804301c40d0040,60,0x1e801bc029011d01b8013406480ba01f2036007780e4016c03e806e80d0028e04b409c813b028604d00998132012201a80828117022201000b1002b02c2054806b01010198033803c00790242048c093007c02a001ec03e807e010002e004280b902ac035c08f015d00ee05800ac80da⟩, ⟨0xff06c03041700a904402180e2068,45,0x5300dc043005280ac00d6045c08880b70290034406500ab005800ac027814f012400e8049816302a40358080807a01040330067007800f20494094007c00fa01f804000b8010a02e40ab00d700ee05800ac80da⟩, ⟨0x7f83601820b805482180e2068,45,0x1060122028c09a813f00d605200a30069012e01b4009803a0080027404d002b00d4038007080df0038059003b816001ac01e804100cc019c01e003c8125024c01f003e807e01b4020005c0085017205640ab00d7⟩, ⟨0x1f20d806082e015208603881a00aa040,29,0x680022004801e001a013400ac035009000fe0334012801d0108033003c0079024c01f004000b8010a02e40ab00d7010605940ac80da⟩, ⟨0xd8585200f2071034015409203b,9,0x680022004804d801a0134009400e8084⟩, ⟨0xfd06c03041700a904c822010c019,22,0x8180b601e4052009a004301a2034c08080cc00f001e403e807e01b4020005c0085017205640ab00d7⟩, ⟨0xd806082e015208804301c40d0040,60,0x4e00a003100600118042004b00e601ba034009d8136025c04a808680f0015c04d00998132011a022c04780ea02d001040ab80fb00d4059c03b816601500224080808601020330093012700f8054003d807d00fc020005c00850172055806b815302a8033803c0079010605940ac80da⟩, ⟨0xf906c03041700a904402180e2068,40,0x2320350016002b007800440340012013402a003500b300fe03340808086019801e003c812600f801f403f00800170021405c815601ae020c0b280da0032013c0498169008e009400e8159⟩, ⟨0x6c03041700a904402180e2068,59,0x294051006e00a202dc05080a8014005200530115021a0344023002c00560110032803a012401dc0b500ca009e053c04a009302d20358080807100ec0198033808601980494094012900f80550067007800f201f403f00800170021405c815602a2054003d80d7010605940ac80da⟩, ⟨0x6d9b5e9a9b12405202000fd07083601a00c105c02180d00600248100032008,6,0xc003c011a02a0047808e⟩, ⟨0x3601820b805482180e2068,41,0x1100d000f000900a801660154065804f0074024c0b6009a005603a803500e001c200700b580cf0106059406b0086019c01e003c8125024c01f003e807e01b4020005c0085017205640ab00d7⟩, ⟨0x1b9312403c41d00e106c03401820b8038018008003b,11,0x31c0a5811802660234045808f0106022003e807e⟩, ⟨0x7f83601820b8054822010c068,58,0x68130008402e806280d8015403bc08d0117022203e806e80e4016c02dc03500d00288051c09d013c00ee00f805780b1023c054806b01010102020806600ce00f001e4093007c00fa006c015804502dc03a803980c0010c01d40b6807e01b4020005c0085017205640ab00d7⟩, ⟨0x7f03e41b00c105c02a410c068,35,0x6001e00b6015001a80a380b300fe030806b00820198033803c0079024c01f003e8073003600ac060008600ea05b403f00800170021405c815601ae020c0ac80da⟩, ⟨0x7f03601820b805482180d0049,39,0x5405000ba021e01c80a58146016c006004e80d60198049803e0154019c01e003c807d019001cc00d802b0180021803a816d00fc020005c00850172055806b808300ee05c00ac80da⟩, ⟨0x3601820b8054822010c068,57,0x60025c03d8018014a021002a006381150206043408c00e401cc02d806e80d0026e04ac0a3813c016001a80b8807702e0020c0b7804c02020208066007800f2047c03e015000f601f4015804502dc03a803980c0010c01d40b6807e01b4020005c0085017205640ab00d7⟩, ⟨0x1b00c105c02a410c068,33,0x11c00e401d00a5814600da01000b8806a01c205c801580c000e601d40b680d6010c0208067007800f2049803e007e01b4020005c0085017205640ab00d7⟩, ⟨0xd806082e0152086,34,0x3f807700a802f80278094012605b807500c000ea032003800bf02e601c4043007e01b4020005c0085017205580a8815000f6035c0a98154019c01e003c8159⟩, ⟨0x3a41820b805482180e2068,38,0x1000000dc00ac004801701d8029c054001302ce006804d007700d4033407d815201ac009400e8086008e021004080da019c01e003c80b8010a02e406b812600f805640568174⟩, ⟨0xd8583841b209904301c40d003b,11,0x59c03b80a800d403b807600eb01b40218093007c⟩, ⟨0x1b0bd6383841b208603881a009203b,27,0x8000006e00ee002400b8114014e02a003400130022026806d0025003a021802380ce00f001e4093007c015a006c0158176⟩, ⟨0x4d80f205701f00dc064019,4,0x5200d80150064⟩, ⟨0x3fc1ac0c105c02dc15209804402180e2040,34,0x2480f7009402f007280e701a4034006a812f025804d00988091020405540808071010c01ec04080cc00f001e403e807e01b4020005c0085017205640ab00d7⟩, ⟨0x37afb0bcf4e6ec15c09803c81c40aa03b01800a403200e,11,0x1b8001805b00000084004005a004a00740238122⟩, ⟨0x6d81820b805b82bc152093,3,0x39407b80fe⟩, ⟨0x1bd7d85eb1f3d39bb07083641920ae04c01e40e205501d80c0052019,5,0x22006405e801a011f⟩, ⟨0xe806483041700a904c022010c071,55,0x46c02700f8009a05f00bd80d0025e04b409a0131026605600bc810100f4020403e807e0100055802f00ea012402ac05680cc01500428043006302f002a808581740170021405c80ce00f001e40a900d600ee01fc06d002b024801f002f806702a001ec0ac80d7⟩, ⟨0x7403241820b8054826010c071,2,0x70817d⟩, ⟨0x1820b805482180e2068,13,0x17e00d405dc0bb017502a4035805c008502b202e406b8174⟩, ⟨0x4001fe0f1074033c1820b805b82800e0040,5,0x135029a02440630102⟩, ⟨0x1b93d0a850026c13408003c41d00cf06683041700a004c81e40e005702a80ec052019,19,0x98014006200c203c409a814d021e020c0c0006302f000d0021803500cc019c02f80c8⟩, ⟨0x1820b8054826410c068,55,0x30c017002d030201ac05000160028006403b80aa015001a802600ee01da03b007580e002a403580808025003a0218023807a010403300918124024a049803e015000f60550067007800f201f403f00800170021405c80ad02e801d40ab007302fe056406b80da⟩, ⟨0x1b66d8585200d406802c015c0aa05002480a4032008,2,0x7003b⟩, ⟨0x7c83041700a904402180d0049,66,0x6d80e201e803f40680063003c03f002c00390066012001c002f0062011800f805d0306028000a00aa0150045808a015201ac04040388066010c011c03d00cc023e0484093007c02a001ec03e807e0100054c0aa00ce00f001e4056817401d4006c015818200ac013003a81560170021405c807302b2035c06d017f⟩, ⟨0x1af4d4d85202000ff07883a01c20d5068033c1400700340180092019,5,0x147029802d40630040⟩, ⟨0xcf489201fa0f107403841a00cf06082e010c0700300100076029,19,0x400004014b00000164099800400ae03f00458087004a0074023807a00fa01f806d00c8⟩, ⟨0xd85ea6c1d00d906082e013008603801a00c005402480ec070029,43,0x31000200010000028000300980018057c02281860106061401f8113014e02a00a90025003a0218023811f024c01f00a8007b02a8033803c007900fa01f806d008001700214056807502ac03a800d802b⟩, ⟨0x1b37d0a87583a413608003fc1e20ea074035c19e0c105c028012c0790380100076029,7,0x14003180bc030003a00388086⟩, ⟨0xcdd85200d00580278124076008,3,0x4c0348099⟩, ⟨0x7f83201820b8054822010c068,73,0xc101ea002c0308063001400c0028010e008a02f008d818801d0038c07480d0028405040a0014c029205280630155020201c404300810198048008f812402a001ec03e807e010001ac0c4807a010402a40500014030e00d003b8184009801d40ab00b8010a01cc06d017f0172035c0568174003600ac0c1006a024c01f00aa00ce00f001e40ac80d6⟩, ⟨0x3201820b8054822010c068,41,0x14c0164043c00c00830314028000a00a9030e00d003b818400980358093007c02a8033803c007900fa01f804000b8010a02e40568174019001d40ab007302fe035c06d001b005606080350159⟩, ⟨0x361610007f83e41d00e106c823810c0700340124076008,25,0x6e012a02f400780d9012e029009c013e02920318040007502ac01ac0c480ad024c01f003d008201b402a008a0086⟩, ⟨0x6c2f53610007c83a01c20d9064023811808603801a0076008,36,0x12c004004f00bb027a027c0a6014a0220043c00c00830318028000a00aa0150045808a00da02aa05480388086024c01f00aa00ce00f001e404000ad019001d40ab006a⟩, ⟨0x35379e907f83e01e20e807083641a00c8060826011c08603801a00c003b,49,0x700c6008002d0000020403fc002802300ba041000780130212025c07480a4028404f80a5814c029202a008900c6030a0100012801d010c011c067007800f204880a8007d00fc01ac0c4806a003600ac056812600f801e804100da⟩, ⟨0x1900c105c02a410c068,45,0x10f0298028005900140152061c01a00180096020c0c70077031a037806f818b00d4035803d812600f80550067007800f201f403f00800170021405c80ad02e8032003a815600e605fc06b80da003600ac0c10159⟩]
def os : List (Nat × Nat) := [(348,0x1fe0e906c03041700a904301c40d0040), (349,0xff07483601820b805482180e2068), (350,0xff07c83601820b80548264110086), (351,0x36160c104c02180d0057028012408203b), (352,0xff07c83601820b805482180e2068), (353,0xff06c03041700a904c822010c040), (354,0x1b0bd6383fc1bc0d806082e011008603c818008003b), (355,0x1fe0d806082e015208804301c40d0040), (356,0xff06c03041700a904402180e2068), (357,0x7f83601820b805482180e2068), (358,0x1f20d806082e015208603881a00aa040), (359,0xd8585200f2071034015409203b), (360,0xfd06c03041700a904c822010c019), (361,0xd806082e015208804301c40d0040), (362,0xf906c03041700a904402180e2068), (363,0x6c03041700a904402180e2068), (364,0x6d9b5e9a9b12405202000fd07083601a00c105c02180d00600248100032008), (365,0x3601820b805482180e2068), (366,0x1b9312403c41d00e106c03401820b8038018008003b), (367,0x7f83601820b8054822010c068), (368,0x7f03e41b00c105c02a410c068), (369,0x7f03601820b805482180d0049), (370,0x3601820b8054822010c068), (371,0x1b00c105c02a410c068), (372,0xd806082e0152086), (373,0x3a41820b805482180e2068), (374,0xd8583841b209904301c40d003b), (375,0x1b0bd6383841b208603881a009203b), (376,0x4d80f205701f00dc064019), (377,0x3fc1ac0c105c02dc15209804402180e2040), (378,0x37afb0bcf4e6ec15c09803c81c40aa03b01800a403200e), (379,0x6d81820b805b82bc152093), (380,0x1bd7d85eb1f3d39bb07083641920ae04c01e40e205501d80c0052019), (381,0xe806483041700a904c022010c071), (382,0x7403241820b8054826010c071), (383,0x1820b805482180e2068), (384,0x4001fe0f1074033c1820b805b82800e0040), (385,0x1b93d0a850026c13408003c41d00cf06683041700a004c81e40e005702a80ec052019), (386,0x1820b8054826410c068), (387,0x1b66d8585200d406802c015c0aa05002480a4032008), (388,0x7c83041700a904402180d0049), (389,0x1af4d4d85202000ff07883a01c20d5068033c1400700340180092019), (390,0xcf489201fa0f107403841a00cf06082e010c0700300100076029), (391,0xd85ea6c1d00d906082e013008603801a00c005402480ec070029), (392,0x1b37d0a87583a413608003fc1e20ea074035c19e0c105c028012c0790380100076029), (393,0xcdd85200d00580278124076008), (394,0x7f83201820b8054822010c068), (395,0x3201820b8054822010c068), (396,0x361610007f83e41d00e106c823810c0700340124076008), (397,0x6c2f53610007c83a01c20d9064023811808603801a0076008), (398,0x35379e907f83e01e20e807083641a00c8060826011c08603801a00c003b), (399,0x1900c105c02a410c068)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 348 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2ec1758b9e5ce2e616f8b665af2d59668aee5712b59514a8853e29e92ec9704ac24c91688924132000fe479a3c81e10e746fc3751af8c885e42d315c8ad05622ae1520a6452c2931440a1c50a28113c89a448a227112885c38a1bc0db06942560fa05902c4140001 else (if page<2 then 0x61d30d1858c28613309183ec1e60e306582ec1660a304d824c10601b0057f0bf35f8afb97dabec5f1af896b0b18582ab7958eaa5530a9554a0a4f51627512dc962496a45521490747722a110c87942020fd03c8064009f94f6e7913a79c48e0e6ad3039790bc45d9 else 0x89dc49e23f10087fc39a13d069824411a085031818405dfe2fee7f63f15f74fb87d03e31f10f737b83c49dd0ecc765ba71cf4e6271e38ddb84db86db36b5b50da56c635c9ab2d3e69eb45d99ec9f648b24191ec8e646322d90ec856423135898c4a624311187ec3b)) else (if page<4 then 0xb485a3ace766fb2cd93ac47618b0a57febdd5eaad0d5faaf755aa9cd4caa6152ea95d3d29e14c6a5c51728b5457a2b505679b3c89e04efe76539d9c04b3e5872c295ccae25572a79524a7250928193c49ba4cf26693148924252018f547763851a88d1465a30d17a else (if page<5 then 0xcdfe6f336f9aecd6e6a334f9a4cd1667f33b99cccde66733198acc2e6032c994bca4e51b27d92ac78e34b17f8a6c4fe24b11787ec35e163087806c01dfaefd37e8beb5f52f997cabe35ec6f5d7a6bd25e86f4179dbc05dfaed3749b8cdc62e2f714b85db46d43691 else 0xd57eabb55ba8ed43e907481a3bd1ce8e346ba33d11684b403a00cffe7f73f99e9cf4679f3c99dccece75b39d9c3))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 23, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 343) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg343 : ∀ k : Fin 5, 6781 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 6832 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (343+k.val)-6781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 348) : 6781 ≤ seedRef (i) ∧ seedRef (i) < 6832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-6781) := by
  have h := origin2Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6781 ≤ i) (hi : i < 6832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-6781) := by
  simpa only [show 6781+(i-6781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-6781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6832, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs343 : i < 343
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State3]
  by_cases h : i<6832
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6832 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6832) hj
    change Sat f (wantedMask (i-6832))
    rw [q]
    exact outGood f good _ hj
