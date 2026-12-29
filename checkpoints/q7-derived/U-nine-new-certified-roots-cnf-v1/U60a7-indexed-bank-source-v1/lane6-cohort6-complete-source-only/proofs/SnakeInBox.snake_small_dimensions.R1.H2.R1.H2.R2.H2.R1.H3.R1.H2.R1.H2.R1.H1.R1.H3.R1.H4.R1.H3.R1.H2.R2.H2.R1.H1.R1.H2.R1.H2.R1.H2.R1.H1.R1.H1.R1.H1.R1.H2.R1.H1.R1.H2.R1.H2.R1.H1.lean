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
def ws : List Nat := [0x198e009002800c004, 0x1a00ce0580280124076004, 0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0x6f5c0ca04d0120050010005, 0x6f5c0aa04401a80b4010005, 0x64012005, 0xdebe6e80aa0440120064018005, 0x6f5c0ca0550120064018005, 0x37af9bacc602600880350120078018005, 0xb401a005, 0x37ae04401680a4028005, 0x2a806402a005, 0x9a02d00f203b01a8090032005, 0x5200f20680268124032005, 0x1680a404a005, 0x3280b404a005, 0x3280d404a005, 0xa802500a803400a404c005, 0x4b017009403c01000710338140052005, 0x37ae05502480d405a005, 0xdebec2c1e00a801d80e005a005, 0x25807103280ec05a005, 0x6c2c2580f003300ec05a005, 0xdeb83c00e2067026812405a005, 0x15004b01500710338134076005, 0x33d212c0560194076005, 0xa802580a8036019c076005, 0x32812408a005, 0x32815408a005, 0x5200f206502c0140092005, 0x1b66d8585200f206a0328184092005, 0x9704b014803c8194092005, 0x1b00c6053026412c094047021c030006, 0x3380a404e007, 0x67a73760ae01d80c0052007, 0x33812408e007, 0x9402a00d00300148098048008, 0x5200d00500248118088008, 0x5200d0055028012408c008, 0x5200d006502b8134092008, 0x3591a9b0a4039c18e0870340194092008, 0x290110048014009, 0x198e0248048014009, 0x7600b, 0x9601b007803001680a804800c, 0xcdd00b403c00d, 0x19e905701b807600e, 0x11e00f, 0x76013, 0xdc9ea7342a13407c02d0048014, 0x12a015, 0xcdd04001b00d506082dc15a0990438100076018, 0xcf40260076018, 0x1a9c0640260090018, 0x45a0d806802c014009904a023010e018, 0x8b41ae0d505c026410e018, 0xcc02e014009904b0250110018, 0x6630130018, 0x492018, 0x104042019, 0x1c80d4052019, 0x96028004101f00f0052019, 0x3c80e406e019, 0x2800790388104076019, 0x308164092019, 0x3c8164092019, 0x33d00a805100a003c01c, 0x19ba050826403c01c, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x1a4106001e4076020, 0x62021, 0xcdd0260082021, 0x2900790328154092021, 0x76023, 0x1a9b09602b411a06501d80c005a024, 0xdeb81d00d0065026812405a024, 0xd0a84d016807903280ec070024, 0x6f5c0e806c0340194088024, 0x5681b405a025, 0x14a025, 0x9402a00e204901a80b4052026, 0x19e905701b8076026, 0x3380bc052027, 0x1c80dc052027, 0x19c08e027, 0x1bc0ce027, 0x14e027, 0x1b0b0540190076028, 0x54019c076028, 0x648224076028, 0x35380e706002a0080028, 0xdb302a010c028, 0xd4d02a010e028, 0x66ec150028, 0x4b2028, 0x36160f905c819c076029, 0x6a6845a140050821c076029, 0x290067030815c092029, 0x3881a40ce029, 0x7602b, 0x6b01e20cd05e02b414802c, 0x4ba02c, 0x19bb078021c07602d, 0x36819409a02d, 0x114834017a0ad050023811002d, 0xa804c8258124013809802e, 0xd0a679c35c0ee05f029811c02e, 0xd0a679c15c02e, 0x67a415c02e, 0x6202f, 0xa2031, 0xa800e2031, 0x76033, 0xda03d01780b805a8290128034, 0xd20684c168034, 0x6854168034, 0x4ca034, 0xd20684c16c036, 0x685416c036, 0x9240b2039, 0x7a03b, 0x7e03b, 0x1900c0033812008003b, 0x33741c008003041700b7056828008003b, 0x1b0b08083e408203b, 0x1b93cdd07802000e106c03340c003b, 0xfc04001f20f407083540c003b, 0x1a4106001c40c203b, 0xd8581980c803b, 0xcf4821c0ce03b, 0xd603b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x66e810c03b, 0xd85e7a010c03b, 0xcf4030414203b, 0x38414203b, 0x1b9308083e418203b, 0xd8583e419203b, 0xdb283841a203b, 0xdb283c01a203b, 0x6e4c1d603b, 0x1b93d2084041e203b, 0x1b0bcdd84041f203b, 0xdc983f81f803b, 0x331e03b, 0x33cc03b, 0x367203b, 0x36ce03b, 0x6f5b72603b, 0x1a9c0640300090040, 0x12408b02000f907903a81c00c105c02bc132040, 0x7002000c105e02dc140040, 0x7002000c105e02e0140040, 0x6904180040, 0x6a68180040, 0x5c01e007103701a00c2041, 0x1b0b07802040c2041, 0x960182041, 0x18a045, 0x6904190048, 0x6a68190048, 0x14409e049, 0x1c40a2049, 0x3081640ae049, 0x35e80d606a01840b2049, 0x5c01e008003881b80ce049, 0x36cdb0b03c81a80d2049, 0x4001d80e106e036019a0c405002300c004c, 0x2000ec070836019a0c405002740c004c, 0x11083541a00cd062023c10e04c, 0xe603b01a00cd065031011804c, 0x11083b01a00ce066831011804c, 0xe603b01b80d0066831011804c, 0x11687301d80dc066831011804c, 0xcdd83c819804c, 0xd646a6c19804c, 0x15009904b024807883bc1ce04c, 0x2000ee07083701b00d7067828010e04e, 0xd646a6c19c04e, 0x3881bc0ce04f, 0x77833c19604f, 0x5c01e007103701b00d0050, 0x1c40c2051, 0x35e9ac707083640ac054, 0xd7a6b1c1a8054, 0x3c81d40ca055, 0x1aa055, 0xd7a6b1c1ac056, 0x1b2059, 0x4001c20d806803341600a004e8238110060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0xdebe6e84620e0068028011c061, 0x9601c2061, 0xd9c6c2c1c8064, 0x1b0b07301f80f8065, 0x1ca065, 0x1a4112e01e40d4069, 0x7881c40de06d, 0x1da06d, 0x1de06f, 0x6d941e40f003f01f00e4070, 0xf804001e20ec073838415a070, 0x23007903c41dc0ea0740384160070, 0x542070, 0xa801e2071, 0xd85828c0fc07c, 0x6bd40fc07c, 0x202081, 0x2210510248114086, 0x6a68144086, 0x36018c0b8053028013209604a0238110087, 0x1c807883a01ce0d50680324110087, 0x264112087, 0x29c112087, 0x8a41a00b0050025c118087, 0x27c11e087, 0x2bc11e087, 0x126087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x1c1070833416a0b00568280132087, 0x6a6c1e00e5064028413e087, 0x7382bc14e087, 0x73832418e087, 0x8881d00e706a8340192087, 0x88c1a00b00500238118088, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x11483c419a0b0056828011c088, 0x11803a01c80d0066032418c088, 0x19608b, 0x8c41b80bc050027412808c, 0x11e08d, 0x33415a08d, 0x8741fe0e105b827c12c08e, 0x33c15e08f, 0x36c1b207b03c81820be05b829812c092, 0x36c0ff07c830416e093, 0x88c1c00c00508278138098, 0x492098, 0x6082e416a099, 0x7083641aa099, 0x7c83841b2099, 0x37414209d, 0x6082f415a09d, 0x6e835419a09d, 0x7083741aa09d, 0x39418a0a5, 0x3a41ce0a7, 0x4b20a8, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x4921c0080030416a0ad, 0x1620af, 0x6082fc16e0af, 0x7c83d41ca0b5, 0x7c83dc1ae0b7, 0x7e02000f907b03d01b00b8, 0x72835419a0c5, 0x3d41ca0c5, 0x3c41a20c9, 0x7883a41ce0c9, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7c83d41ca0d5, 0x7c83dc1d20d9, 0x1ce0e5, 0x3d41d20e5, 0x5420f0, 0x6d9b6160f3, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae171, 0x444199, 0x4421ad, 0x4521af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4621c1, 0x4421cd, 0x4601cd, 0x4381e1, 0x4501e1, 0x4581f1, 0x4601f1, 0x4381f9, 0x4401f9, 0x4441f9, 0x4501f9, 0x4581f9, 0x4601f9, 0xa844b8248, 0xa804b8258, 0x34259e7, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x36c9b0b, 0x3725b0b, 0x4d80f205701f00dc064019, 0xf884001d80e106e034019a0a004f82300c004c, 0xdb36c2c39210007903c41a00c905802b4144070, 0x1a9c064028810c048, 0x1b0b06a032018007101d80a4032005, 0xd8583e415203b, 0x361610007c83b01b00d405681800a804c02280ec06c005, 0x37ae25808003e41d00d806a02e00ac05401d80d8052005, 0x1bd7054019c0b005002480a4010005, 0x1b0bd4d08b41b00d505c00ec052018, 0x1bd7cdd09602000f907603a01ca0cd06402e016e06702400ec0720290120064018005, 0x685025c08f043819c076029, 0xd8583e41e203b, 0xd8583e40ca03b, 0x33d21f907302e015e0ad054023810c071037819c06802d, 0x6c2c1f208601d80dc052004]
def ts : List Step := [⟨0x36160f904300ec052004,71,0x20c06380ab0186043003d8154021a054c07b00ba0176042c05e80c000f0014c0140055004c0310012002500460004000009802360484091009c028801d0035010502760464082014a022e032804d002b009c00b4019006400ce02140a9014001b404f40468096011802a80a401410284035c06b009101a20544045811a013602200450143⟩, ⟨0x6c2f58e1f808003e41aa0b805b816409203b,15,0x20c06380ab01860430086809b01ae022c04500c4022a03280a9009a⟩, ⟨0x1b0b07c8218076029,75,0x3e004200d9012e03180788113022402c805a8128025c04e009a013502ac030005300f40050009c03d80b600b20160067814d00320058009801c02aa04f80550096027a05000a4008c011a036804d01410284035c06b011b0238048404e01440122024c035010502760464082014a00560138016803200c8019c042815201a20544045811a013602200450143⟩, ⟨0x6c2f48210007c82dc076029,67,0x39c0640046018c040008900b5016204b809c8138026a055806000a60050009c0a680f4015402dc0a000a7027e0120024814201ae04840488093020a032804d002b009c00b4019006400d601a809d81040034033c00e011c00b2004c0010157023602700a2011900ce03440a8808b0234026c044008a028605280428152⟩, ⟨0x1b0bd4d87e41f20d5062023810e03b,44,0x1ce032002300c60200044805a00f4016e0120024814201ae0244049810501940268035806a0276041000d00d10116046804d80880114050c067801c000404640a8814a010a054808e009c028804e40970135⟩, ⟨0x3617a9a0fc84001f20d806a82dc076029,25,0x80014400fc0a7006500fa01f8090009c02880414032008502a401ac0ab806a027604640a88104029404e00968139⟩, ⟨0xd85ea6c3f20f906a823810e03b,24,0x21c056405b814201ae032804d001a0004047004e0144010a05480a5011901a20544045811a013602200450143⟩, ⟨0xd8587e42000f906a82dc076029,30,0xa680c401540568054015b0122052806881510116046804d80880114050c015804e005a00c80010150027c0560042815202ae047404e0144⟩, ⟨0x5200e206802a812408c008,2,0x1400aa⟩, ⟨0x1bd7d2066e83f20e5068032018a0b8056823810e05502400ec05a029,32,0xda0374022807600ee00dc01a000600100030081010f014c0120024813c013205040a100d701160228015804e005a00c80058010000404dc0938135⟩, ⟨0x1b0b0fc84001f20b70500120076029,56,0x100052401f803701ba03b403e807e02820480049806400d601a80a8011d021201c009f015800ae004c08d8067013204e0096813902b803d005b80a80122050806b801a0004055c08e009c028802140a900d10116046804d80880114050c082813b02320544082014a⟩, ⟨0xd8587e42000f905b8154076029,64,0x1f203f802280e7011c023c0af80b402bc03d005b80a802ba0120024814201ae04840488093020a032804d002b009c00b4019006400d601a809d8104010c0068067801c0238016400980020236046403380d102a2022c08d009b011002280a1814a02a004f80ac008502a4055c08e809c028804d80970135⟩, ⟨0x6c2c3f210007c82dc076029,59,0x320064814b0188009c0a680aa00ca02a00a000c002c0057009c813801ae0480090809101260414015804e005a00c8035801a019e007008e0058002c01a809d810400b2004c001011b0232019c06881510116046804d80880114050c0a50150027c0560042815202ae047404e0144⟩, ⟨0xd8584001f20d405b8124076029,52,0x21a0460086014c015801980a580c4004e05340ae80aa01ae048408280ca013400ac027002d0064019000d00cf0038047002c001600d404ec0820059002600080ab811b0138051008c806701a20544045811a013602200450143029402140a90161⟩, ⟨0xd85e6e82000ec06c034019a0c405b82c011c08c043818009803b,16,0x1ea037c04b8046026004c408a00b0015e020804780c70090012404d8144⟩, ⟨0x361610007c831016e0810308120076029,70,0x3c803e00dc00dc07d00bc01ba01bc05900ec024a02cc097812c02540320040010a011c01fc05200c90282024c032006b010c005803500cf0038016c0a8011d021201c009f015800ae004c08d8067013203d005b80a80122050806b801a0004055c08e009c028802140a900d10116046804d80880114050c082813b02320544082014a⟩, ⟨0x1b0b08003e41a80c405b8180076029,74,0x7b812801be0498094812c02540458040010a029e052401f803701fa023c0b180c700fa01f80a081200126032804d006401c401ac00b000b002001a8067801c00b6054008e810900e004f80ac00570026046c033809901e802dc05401620122050806b801a0004055c08e009c028802140a900d10116046804d80880114050c082813b02320544082014a⟩, ⟨0xd8584001f20d406202dc076029,23,0x500b200be02ca046c091009c028804100a500d102a2022c08d009b011002280a1808502a400080ab8162⟩, ⟨0x6c2c2000f906a02dc076029,62,0x91803a01d6039006e8045006e00d0004000c014c059807a00c0016e05000540162009001240a0814201ae0244049810500c801ac005801000d404ec082001a0238054008e810900e004f80ac0057002600080ab811b0138051008c806701a20544045811a013602200450143029402140a90099⟩, ⟨0xd8584001f20b70308120076029,33,0x1402c802f808d81220208043805b80a80122050806b801a0004055c08e009c028802140a5011901a20544045811a01360220045014302ce03280a9009a⟩, ⟨0x6c2c3f010007c83540c003b,7,0x20c063809b022a03280a9009a⟩, ⟨0x361610007c82dc076029,46,0x510140006a00d80ab00c4008405340b400a3017c05a40b3816102440414015804e005a00c8032006b00d404ec082008600b4004c0010157023602700a2011900ce03440a8808b0234026c044008a028605280428152⟩, ⟨0x1b0b08083e40dc03b,22,0x4e80ad0102024006c01410284035c091009c0288024406881510116046804d80880114050c0428152⟩, ⟨0xd8583e4076029,66,0x4f0039006c030c021006601460210064816902b601f0060014d02ba02a80a0015000e0029c09f807b00f405a80b5805900b4015c02c001600260218001015700ce01900158032005a013806b813c0132025008d811d0242048804e014401220344045811a01360220045014300d404ec08c8151020805280428152⟩, ⟨0x6c2c1f203b,4,0xb805b00a9014a⟩, ⟨0x19e9047821c0dc03b,3,0xc00708031⟩, ⟨0x1a9bcdd05202000e106c034016009904b823810e068032818009203b,20,0x16e031401480460186038c07280480092050806b808b011405000160098006400b404780dd⟩, ⟨0x3617a9bd0ae6e82000d506082c014c09904a023810e06502480ec06e024,34,0x2880fb0080036c011016f01f8037408f0003005400b004c0032005a02b8065814201ae022c04500920286023c0638020011205b4001012101380510043809b⟩, ⟨0xd85ea6f42b9ba12c03c41aa0c1058029811c0870328124076037,58,0x5c80ba022402a405c00b7017e030c00f8079001e0514021800a007603e80b800c200fc01d40a100d7023e011c02400cb011602280a000ae011e031c01000870136035000b811c012a04f801a0004005e012400e801100d40084044816d0242000804e014400580260019002d⟩, ⟨0xdebeb23537a15cc604001c20c105802b414008703c81a00ca055024810005a00c,13,0xa001f6041c07300b700f0014001d8015018200240088002⟩, ⟨0x1b0bd4de7a7374258078830410e06e0328124076037,38,0x2b00e800b605c40b700cb018005c80528106012a04f8017808f00d400840638020024202b804d80870036000808e013d008e0124024008902da02700a201420280035c045808a⟩, ⟨0x1b0bd4de7a7374258078830411c0870328124076037,50,0x27807201dc01c406980e801bc040c0b8811a0128032c0490143002e00440600172014a041804a813e005e023c0350021018e008009080ae0136021c00d8002023804f40238049009002240b6809c028805080a000d7011602280680173⟩, ⟨0xd85ea6f3d39ba12c03c41820870328124076037,58,0x690133019e03c801700ff020201c8023007101c003840798174018005c8052807d00d0050806b80470090032c045808a028002b804780c70040021c04d8017012a04f809e81060036047001a0004005e012400e801100d40084044816d0242000804e014400580260019002d⟩, ⟨0xd85ea6f4839ba078830015a087032812407602d,48,0x264034801c00cf01f80300027802e009800f4026804b0142012803e806801ae032c045808a028002480a1808f018e0080044816d0242021c04d8017023802540830034000800bc024801d0022000804e014400580260019002d⟩, ⟨0x6a6f374100078839c1c20d5068030416e0ad04601c00da065030010007602d,18,0x7f8046013e05180968112026602dc069006c019e0120024814201ae022c045008f⟩, ⟨0xcdd04001aa0c105b82b410e07902c812408003b,7,0xec01a80430188011c0248048⟩, ⟨0x3617a9bcf4e6e84b0087033019409203b,49,0x177009e00b8039801f02f0030003d817202ea02940bb0106012a00600088017005e023c049006a018e00840570020010e01f4034009b0284035c0a18121011205b402380490090032c045808a027c04f400d8002023802700a20140⟩, ⟨0x36160f106a82a0076028,51,0x3800900780210017c020803c027401a800b80d50256051c07500dc0282050806b811a023c0480044816d00bc0254083001b0004047004e014402200444053817900c2018004d805d00c4018c09f013d0088012406b004801960170045808a⟩, ⟨0x1b0bd4de7a44920f1060828011008703a01c40d006502200ec048014,27,0x3bc0b7012c016e0338084000500a400cc0a0814201ae022c045011e02da025409f013d020c006c08e009c0288001c01e0002⟩, ⟨0x3617a9bcf4e6e84b00f10648304110087032815407602c,42,0x3480f0024804b40950108020e01e0009005402f6011400680fa00780350066813a027601a80240049010e033000d811c013803a404a813e027a044008880cb01160228060808902da051000f0002⟩]
def os : List (Nat × Nat) := [(341,0x36160f904300ec052004), (342,0x6c2f58e1f808003e41aa0b805b816409203b), (343,0x1b0b07c8218076029), (344,0x6c2f48210007c82dc076029), (345,0x1b0bd4d87e41f20d5062023810e03b), (346,0x3617a9a0fc84001f20d806a82dc076029), (347,0xd85ea6c3f20f906a823810e03b), (348,0xd8587e42000f906a82dc076029), (349,0x5200e206802a812408c008), (350,0x1bd7d2066e83f20e5068032018a0b8056823810e05502400ec05a029), (351,0x1b0b0fc84001f20b70500120076029), (352,0xd8587e42000f905b8154076029), (353,0x6c2c3f210007c82dc076029), (354,0xd8584001f20d405b8124076029), (355,0xd85e6e82000ec06c034019a0c405b82c011c08c043818009803b), (356,0x361610007c831016e0810308120076029), (357,0x1b0b08003e41a80c405b8180076029), (358,0xd8584001f20d406202dc076029), (359,0x6c2c2000f906a02dc076029), (360,0xd8584001f20b70308120076029), (361,0x6c2c3f010007c83540c003b), (362,0x361610007c82dc076029), (363,0x1b0b08083e40dc03b), (364,0xd8583e4076029), (365,0x6c2c1f203b), (366,0x19e9047821c0dc03b), (367,0x1a9bcdd05202000e106c034016009904b823810e068032818009203b), (368,0x3617a9bd0ae6e82000d506082c014c09904a023810e06502480ec06e024), (369,0xd85ea6f42b9ba12c03c41aa0c1058029811c0870328124076037), (370,0xdebeb23537a15cc604001c20c105802b414008703c81a00ca055024810005a00c), (371,0x1b0bd4de7a7374258078830410e06e0328124076037), (372,0x1b0bd4de7a7374258078830411c0870328124076037), (373,0xd85ea6f3d39ba12c03c41820870328124076037), (374,0xd85ea6f4839ba078830015a087032812407602d), (375,0x6a6f374100078839c1c20d5068030416e0ad04601c00da065030010007602d), (376,0xcdd04001aa0c105b82b410e07902c812408003b), (377,0x3617a9bcf4e6e84b0087033019409203b), (378,0x36160f106a82a0076028), (379,0x1b0bd4de7a44920f1060828011008703a01c40d006502200ec048014), (380,0x3617a9bcf4e6e84b00f10648304110087032815407602c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 341 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2bd15a0aae52528b93d89ca4c8252927092a4381fa0f3478a3821a40c645e42b41588ac052a28713c094038c1bc0da05a429814b0a084c0258121090047822010a084841820a10306e83341980c5056824410c07f03881a40cc06302b01480760310148094040002 else (if page<2 then 0x5f22f8d7c4b67582ac11594ac75632a454c2a57528287142ea16503a76137c99b4c2a5892ae920478230915a8aa42020e902480f3fe9fdcfec7f53f29f88fc07c33e09ee0f507a73cc9e04eec76e3b51d3ce2070a3799b1ccf463c308983cc1a6082e91740b7c59a else 0x7b83cbde20efa774bb65d5ce657313981c6ee3671ab8d1c36e097033761ba8dc06dbb6b5b50da46d135c9a7ad0367bb3a19ceccd664b2cd8f6c4e626b131896c4a6243119884c3f61e30ed874c3661630ad84cc2460fb079838c19609303d802bfa5fcafdd7d6be6)) else (if page<4 then 0xaa7551aa6552ea8cd3d29cb45fa29d11e85f4159fecfbe7cf3b59c74dfa6fb37c9bdcd9e6c134b99ccc9263531998bcc42615306978cba65d12e69694ac651d280937499a4492018e146c62d71698b0456e2510fc87cc39a1630a083541a6018fba7c63e21f0af76 else (if page<5 then 0xd1b68d7467a32d10686f427a12d08e84341fa0ed00e8033cf9e4cdde6df33b99bccd6667331985cc065eb2ed96eca9e4ab1a58bfc53627f12588bc3f613f08780ac03df8ef9b7a0bcf5e76f0f77cbab5d32de96d3b61da3ad1b675b39d9c2cdf62db1257feab1555 else 0x1d1ee8df467a31d0ce8574079ffcfce7cf3a79a7c5ee29f13f599a42d20e8ef473a38))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 5, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 325) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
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
theorem origin3Pg325 : ∀ k : Fin 1, 6832 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 6884 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (325+k.val)-6832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 326) : 6832 ≤ seedRef (i) ∧ seedRef (i) < 6884 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-6832) := by
  have h := origin3Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6832 ≤ i) (hi : i < 6884) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-6832) := by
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
theorem origin10Pg326 : ∀ k : Fin 3, 7231 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 7316 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (326+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 329) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7316 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7231) := by
  have h := origin10Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7316) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7231) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg329 : ∀ k : Fin 2, 7360 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 7408 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (329+k.val)-7360) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 331) : 7360 ≤ seedRef (i) ∧ seedRef (i) < 7408 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-7360) := by
  have h := origin12Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7360 ≤ i) (hi : i < 7408) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh12) (i-7360) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7360+(i-7360)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt12 (i-7360) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg331 : ∀ k : Fin 10, 7408 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 7455 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (331+k.val)-7408) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 341) : 7408 ≤ seedRef (i) ∧ seedRef (i) < 7455 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (seedRef (i)-7408) := by
  have h := origin13Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7408 ≤ i) (hi : i < 7455) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh13) (i-7408) := by
  simpa only [show 7408+(i-7408)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt13 (i-7408) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7455, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs326 : i < 326
  · by_cases hs325 : i < 325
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
  · by_cases hs329 : i < 329
    · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin10Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs331 : i < 331
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 40 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 40, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<40) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<40) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State14]
  by_cases h : i<7455
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7455 < 40 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7455) hj
    change Sat f (wantedMask (i-7455))
    rw [q]
    exact outGood f good _ hj
