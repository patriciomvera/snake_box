import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x2a80d402a006, 0x3280a404a006, 0x2a812408a006, 0x81408c02600b0038010007, 0x13c01e007, 0x2b806402e007, 0x37ae06702b80a403e007, 0x27812408e007, 0xd805002080fc07802d012007c018008, 0x6f5c13008602300e006a026010005801c008, 0x6d9f591a9bd0a679c4b01f008003c81d00d003800c0040008, 0x32009, 0x52009, 0x26010c009, 0x1a9c064028810c009, 0x4b015806c01e00b404800c, 0xa603300d805c028013408800c, 0x1ac8d4d853019c0cc036017008800c, 0xb403c00d, 0x13405a00d, 0xd0a679c3580ec055029009a00d, 0x46013005801c0080032014, 0x9a02d00e803c01c00d4048014, 0x5500e805c02c0154088014, 0x8602b806402e015, 0x2c806402e015, 0x2a80d4032015, 0x2a80d403a015, 0x46013005501c0080032016, 0x46013005801c0080032016, 0xfc03e017, 0x7c83a01ca0e106802e016a0b0051022010c018, 0x26010c018, 0x548270112018, 0x384142018, 0x492018, 0x37ae05c01a80b403a019, 0x6f5c0aa04d02080b403a019, 0x6f5c10207d02680d403a019, 0x2080e4052019, 0x2080e406a019, 0x2080e406e019, 0x2c815c092019, 0x6d9f58e1f808003e41e40e805c0164092019, 0xd7a6a6c2900d606701a0092019, 0x1af4d4d85201fe0e106f81a0092019, 0x37ac0e705482180aa019, 0x35e9ac706b03500b2019, 0x920132019, 0x21803c01c, 0x2080fc05e01f, 0xa0030008203e01a80b4052020, 0x12e050018004101f00d405a020, 0x1bd7d646a6f3ce1ce0d703fc1dc0e1066032817c0aa044812405a020, 0x37ae0c004c02180fa04101c00dc06a020, 0x50018004101f00f0070020, 0x50018007d02080f8070020, 0x46013008602b8124070020, 0x35e811806b035013008602c0124070020, 0x8c03e41c20d90430154070020, 0x218082021, 0x9601f409a03c01800b4054024, 0x10802d00e803c01c00d806a024, 0x6f5c0e806c0340194088024, 0x1a80b4052025, 0x3280b4052025, 0x5481a4052025, 0x14a025, 0x4a00d003801a80b4052026, 0xd0a679c25c0ae033813c07c026, 0x2900670268124052027, 0x5481a4052027, 0x14e027, 0xd403a01700ad054823405a028, 0x10007883941a00b805482200e0028, 0x97443810007883a01a00b805482200e0028, 0x45810007883a01a00b805482200e0028, 0x6a01d00b80548290110028, 0x2000f907403601aa0b505682a4110028, 0x6d9b61622c08003e41d40d805c02a4110028, 0x6a01f20e80548290132028, 0xd403e41d00e105a82a4142028, 0x6a01d00b80548298148028, 0x10007c83d01ce0b705802a4148028, 0x2000f907a03a01b00d105c02a4148028, 0x6a01d00b805a82a414c028, 0x4b2028, 0x2080e406a029, 0x2080e406e029, 0x4b80c00300104072029, 0x6f5f5900ce066028810c0680338124082029, 0x36cdb0b03501a4092029, 0x1bd6d8581a4092029, 0x6c2f47e0e006401a40c0029, 0x347e0f006401c40d2029, 0x960152029, 0x15602b, 0x8841d80ae056829011802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x3881b409a02d, 0xd0a679c35c0ee05f02a811c02e, 0xd0a679c15c02e, 0x5c01e007103601a009e02f, 0x82031, 0xc805a0218090034, 0xdb302d010c034, 0xd20684c168034, 0x4ca034, 0x2300980430160082035, 0x5a82cc14a035, 0xdeb02d810c036, 0xd20684c16c036, 0xcf4046014409804301600aa038, 0x1bd707803601aa0b8038019c0c0038, 0x6f5c1e00c805c01c00ce038, 0x40810407e039, 0x2040fa03d, 0x69033ce0e7054829c08203f, 0x17e03f, 0x4081f40c2041, 0x4081f40e2041, 0x6c2c1d20a904302040f0041, 0x4081f40f2041, 0x1b0b0780380102041, 0xf906082a410c041, 0x974182041, 0x290068028012408c044, 0x29005702a813c092044, 0x29006702c0140092044, 0x5200d006702b8154092044, 0x53019806c02e0134094044, 0x328134092045, 0x328154092045, 0x18a045, 0x33815c092047, 0x18e047, 0x1a9c064028810c048, 0xdeb032010c048, 0x36cd9e812c85302900ea05101f40d006502e013c09a049, 0x14409a049, 0x29006802c015409a049, 0x52809c04b, 0x11083b01a00ce066831011804c, 0x4420ec07203701a80d0066832011804c, 0x6b2353622107883a01ca0d906a82b414804c, 0x1ac8d4d87301e20dc068031015a04c, 0x3591a9b11083b01c80d0065032015a04c, 0xd646a6c19804c, 0xdeb033810c04e, 0xe703fc1e20e1067831811c04e, 0x1ac8d4d87381dc0de068032811c04e, 0xd646a6c19c04e, 0x96419e04f, 0x5c01e007103701b00d0050, 0x1ac8d4d8338198051, 0x1a2051, 0x358e0e106c81e00ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6b241a8054, 0xdeb035810c056, 0xd63e9041ac056, 0xd7a6b1c1ac056, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1b0b07001980c8060, 0x1b0b07203800c8060, 0x1fe0f907883a01c20d805c02800e0060, 0x1b0b07e03800f8060, 0xd20838010c060, 0xdb3038010c060, 0xdeb038010c060, 0x1a907f83e41d00e106802e0132060, 0x1fe0f907403841b00d005f82e0140060, 0x2000f907403941c20d506682e0140060, 0xff07c83a01c20d706802e0140060, 0xe484001f20f207503a01c20d806802e0140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x4900e506002a414a060, 0x2a012e03e4172060, 0x26412e0920180060, 0x7802000e106f03701b0060, 0x1b0b07303901c0060, 0x1b0b07f03f01c0060, 0x6bd41c0060, 0xd9c6c2c1c0060, 0x36160f003f01f00e0064, 0x2c40e0064, 0xd9c6c2c1c8064, 0x1b0b07301f80f8065, 0x1ca065, 0x36cdb3707503980d4066, 0x366e0f007281c80e0066, 0x1b0b07803980e0066, 0xdc9ece41cc066, 0xf107603601920c60580220102069, 0xfa06b, 0x2040fa06d, 0x1da06d, 0x1de06f, 0x6c2f3d00fc07802180f8070, 0x2000f107283401700ad0548298110070, 0xf907903c41d80ea07403401780ad0550290118070, 0x46010007903c41d00e607082b4144070, 0xf804001e20e506802b4152070, 0xd484001e20e706802b4152070, 0xdeb6c2c3e00f906802b4152070, 0x10007c83c41ce0d806482e0152070, 0x1b670f804001e40e806682c015a070, 0x22c08003f81f80f20788340160070, 0x23008003f81f80f207883a0160070, 0x2000f907a03c41d80e806c0340170070, 0x22007f83e41e20e806c0340170070, 0x22c07f83e41e20e806c0340170070, 0x11803fc1f20f10728340170070, 0xd483f81f80f207883a01a0070, 0x1b0b07803981c8070, 0xdb283c01d6070, 0x1b0b07f03f01e0070, 0xd63e9041e0070, 0xd9cec2c1e0070, 0xdeb6d941e0070, 0x6d9c1e0070, 0x542070, 0xfa073, 0x2040fa075, 0x3cc10c078, 0x36ca0fe07a835416a078, 0xd85828c0fc07c, 0x361610007c83a01b00d506803241700b505682a40fc07c, 0x36160f907482a40fc07c, 0x6bd40fc07c, 0xdeb6e4c0fc07c, 0xfe07d, 0x1fa07d, 0x6bd41fc07e, 0xdeb6e4c1fc07e, 0x1fe07f, 0x202081, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x32c0d604f026012e086, 0x110828813a086, 0x118828813a086, 0x10e828813e086, 0x6798144086, 0x6a68144086, 0x6082e0152086, 0xd4d02e0152086, 0xd8502e0152086, 0x38c0e6067032018e086, 0x38c0e606b032018e086, 0x7181f20e6070836418e086, 0x3ac1a8086, 0x3e41e6086, 0x3724086, 0xd403a01700b00548298148088, 0x9603500e805c02a4148088, 0x1f80e404001f20e50708324170088, 0x11104001f20e50708324170088, 0x11e089, 0x2a4132089, 0x142089, 0x324152089, 0x970192089, 0x1a2089, 0xd603b01780b005682a814808c, 0x14208d, 0x33415a08d, 0x14208f, 0xdb03fc1f20be05c02dc14c096, 0xdb03fc1ce0be05c02dc152096, 0x8b41ec0f206f035c18c096, 0x5f82dc14e097, 0x7601c00d906b0350190098, 0x492098, 0x384142099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x7c83841b2099, 0x3780fc06002f416809c, 0x3b80fc06e835019809c, 0x3b80fc07003741a809c, 0x38414209d, 0x3f81f80f207503981c80a2, 0x4420f207503981c80a2, 0x22107f83981c80a2, 0x2e01520a3, 0x1fe0f907a03601920b505802a414c0a4, 0x8841e80ec07403941880a4, 0x8881e80ec07403941880a4, 0x8a41e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x6d81ec0be05c02dc1640a6, 0xdb06c81ec0be05c02dc1680a6, 0x5b82bc1520a7, 0x7382dc1520a7, 0x4b20a8, 0x2c415a0a9, 0x3c41620a9, 0x7e02000f9072836016a0a9, 0x7c82e416e0a9, 0x10007c83d01b00d006483181700a9, 0x7201d00d806803241880a9, 0x3900f906a83341920a9, 0x7201d00e106b833c1920a9, 0x3900e507083541920a9, 0x6a815c0ab, 0x1d60ab, 0x4ba0ac, 0x9701620ad, 0x10007c83941b00cd06482e016a0ad, 0x7883b419a0ad, 0x15007c01f20f107603a01c20ad, 0x7883b41ca0ad, 0x3dc0f0077839819c0ae, 0x1620af, 0x1e108003f81f80f207883a01a00b0, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x7c83d41aa0b5, 0x7e02000f907b03a01b00b5, 0x7c83d41ca0b5, 0x7f83e41ee0b7, 0x7f83e41dc0e8070835c17c0b8, 0xfc04001fe0f907403601ae0b8, 0x7e02000f907a03a01ae0b8, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x8742000ff07b03b81bc0be, 0x7a83741aa0c5, 0x3b41ca0c5, 0x3d41ca0c5, 0x6b833c1920c7, 0x3841a20c9, 0x3c41a20c9, 0x7c83841b20c9, 0x7281980cb, 0x1d60cb, 0x3841a20cd, 0x3c41a20cd, 0x7083741aa0cd, 0x3841a20cf, 0x3c41a20cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7c83641ae0d5, 0x7c83841b20d5, 0x7c83d41ca0d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x7c83dc1ea0d9, 0x3fc1de0df, 0x3fc1ee0df, 0x8083fc1f20e1, 0x1ce0e5, 0x1d60e5, 0x11803f81f80e5, 0x7f83e41ee0e7, 0x22107f03f01e40ea, 0x22807f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x1fe0eb, 0x36ce0eb, 0xdb383f81f80f2, 0xd85e9041fc0fc, 0x1fe0fd, 0x408119, 0x420119, 0x42a119, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x428141, 0x37ae141, 0x422149, 0x37ae149, 0x42214b, 0x37ae14d, 0x37ae155, 0x37ae171, 0x43a197, 0x4521a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x4621ad, 0x43a1af, 0x4521af, 0x4421b3, 0x43a1b7, 0x4421bd, 0x4621bd, 0x43a1c7, 0x4521c7, 0x45a1c7, 0x4521c9, 0x45a1c9, 0x4421cb, 0x4421cd, 0x43a1cf, 0x4521cf, 0x45a1cf, 0x45a1d9, 0x4421dd, 0x45a1e1, 0x4461ef, 0x4521ef, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3539a41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x366db0b, 0x36c9b0b, 0x37adb67, 0x37adbc1, 0x1bd704c02180b805002680d405a029, 0x6f5b6160e405482180aa019, 0xe006a02180c0054, 0x10007f83e41e20e706c0340170070, 0x4920c005082180fa041, 0x3c01ca0c805c02180e0038, 0xd7a83e41c80d805c02040fa041, 0x25c07f83e41e20d8068021810207d02080b4052027, 0x1bd712e03001300860300160060029, 0x9701f20d904302040fa041, 0x37adb6508003e41d00d806002e014408603e81c00c0041, 0x4b80f907883941c208604081f4082019, 0x44010007e03e41e40f107403901b00d005c02c0144070, 0x97044210007f03e41e20e806c034010c07d03c01c00c0041]
def ts : List Step := [⟨0x4b810007c83c41d00e406c034010c07d03c01c00c0041,12,0x246070c0e681cc01dc039809200b7026204bc0d800e3⟩, ⟨0x12e03e41e20e104302040fa041,23,0x3d00b681090154008001101cb039c058409880ee01e4049003d80fd016e01e403e012f0360038c03d01c9⟩, ⟨0x4b80f907403941c20d006002e01600a204402180c0018,4,0x28a02e000f8023⟩, ⟨0xdebebd348025c12404001fe0f907803a01ca0e106c03501920be05c02c015208603e8180082029,31,0x5040aa012d02680494038814a029000d8017814500da072005b00b8006001a401e0059036e03f00d900f902d6068408381d002aa043009200fb⟩, ⟨0x9702000f907903c01d00e5070836017c08603e81c00c0041,35,0x4180d700b301e8071008b81d102aa043003980bf038a031006100e400b201580de01ca024803ec06e81bd01bc03f407700df036e03f005b812f0360038c0dd00e2⟩, ⟨0x49223106c03401700b005482180fa041,6,0x7a01090388045c07d8124⟩, ⟨0x23107083601a00b805802a4132086,4,0x1e804600848124⟩, ⟨0x1bd7d2009704621b60d406581fe0f907b03a01c20d806802f81700b0054829813c08603e8180082038,19,0x42808200b200de03d4095811200e200d80ea014500da02e00e9803c01f606c807c8124⟩, ⟨0x68533ce25c09602c40d806502080fc078029,8,0x2400c8007804100ce018c09e0142⟩, ⟨0x9701f20e104302040fa041,67,0x23002d808a012a02640aa815a02ba07540eb00f8032206200c481ae035406b003b814d02dc030006e01d2037006cc0dc81b50374038006f80e201bc03740e780c801dc029806480e6036e03f007c817d0306061403c0037030207280e4807b00f806f407e812401e4016402b003c01f602dc03c812f0360038c03d0076⟩, ⟨0x1bd7d85ea6c1e20e0068828810c0740360180082029,22,0x38001010000fc04280a800b4026404a808a00ba05780ad8156013a06d00d900f9030606e00dc80bc⟩, ⟨0x4b80f904302040fa041,49,0x44038e017403101350280054806b8148028a01b405c019803a6036806c81ce03b006d409880bb015801f40eb817c039407240da01b201f201ec0de8059024803f407e00fb025e015805b81b001dc03c807280c900f801e4071807a⟩, ⟨0x5202500fc07c83c81d00e006c03401700ad0548218102070030010405a029,40,0x8c011002b809301140174036011f026a05200b2015301ae05000dc00c60330048807b019f033406e40ba01c301b2036005d80bc017a02b0056807d01e4040c07e00fd036806c807c8124⟩, ⟨0x25011808003fc1f20f207883a01c20d806803201700ad05482180e0068030010405a029,29,0xa30072052c035006c0358052002201a601ae01200680140004e03340910022023004280e180d8015405cc01e01b701f806c807c8124⟩, ⟨0x2000fe07e03c81e20e506802b4152070,4,0x34c05c0068016c⟩, ⟨0xfe07c83c41b00d006402e015208604081f4082029,41,0x1c000d60234073809401ae04040ac817102de07300ee008a037007500dc817501ac03bc07680a6026003f00ed018302f807280de812400fe03c803d80fd027601900ec80e600f801e403d00ee⟩, ⟨0x12c83e41e20d806803201700a904302040fa041,62,0x4b809a0120047801e80b900c003fc0b480ce0296053808e81ac029005900a981a601ae034009501400084048c0ce81a0032c067c0c90120021e04440ed81c301b20360055017303ba01d8034817b02fa076802b018302f807280de812400fe03c803d80fd027601900ec80e600f801e403d00ee⟩, ⟨0x4001f20f107283841a00c905c02b4152070,4,0x34a041c068010b⟩, ⟨0xdeb83c41d80d806482d01600a904c0218102074034816407803801a80a404000e,11,0x6400480160112031c021004702fe00300858020⟩, ⟨0x9641f20f106c03401700a904302040fa041,62,0xc2003e0080023c04d003601080044009806c010e02540738135026c035c0cc010102e203540bb01b90242048c0e601c603be009c01001d4019e034c0ef00a601ca032403b003c026003f00d900f9030a076802b018302f807280de812400fe03c803d80fd027601900ec80e600f801e403d00ee⟩, ⟨0xdebe9002000ff07c83a01ce0e106c03401800b805a02c015208603e810407e038,18,0x388036025807500c88190035c06a80d58077029a05b801e006c036403e40920078⟩, ⟨0x9641f20d806802e01680a904302040fa041,51,0x29000300b200620088000001b0034028003980c503c40058019804000ae01b00728076007804c00d900f902fe06040ed0056030605f00e501bd024801fc079007b027601900ec80e600f801e406f00fd01dc037c0db80fc037403880f0807a⟩, ⟨0xdeb84001f20f007403981c20d806802e016a0ad05482180e006002080fc07002d,26,0xf0031003800940ea001f012a06b808580a0027a04c803a007301b8031401e013001fa04900db80fc02f606e40dd00e2⟩, ⟨0x1bd708003fc1f20f007403841b00d006002e016a0ad05482180e006002080f007002d,29,0x3901480228059010b021404100ea0189035c06b003b814d03c800dc01e013001f204900bd818101be06dc07e0129037006e40dd00e2⟩, ⟨0x3e41c20d806802e015208604081f4082029,36,0x28e06b80a480f4021201c4010002200b0009c0f280df01bc078c0f0805f01dc01d80320130027606dc07e01b201f2072803d807c037a03f4092007f03b201e403d00f2⟩, ⟨0x3fc1f20e807083401700a905202640c0028,2,0x2800af⟩, ⟨0x1bd707f83e41e00e807083601a00c005c02d415a0a904302040e006002080f005a028,36,0x1320114062815f025a04b802400b500a201480d00189035a06b00a3814900e200a401001e700ea079409480f201fa06c807c812402fc06d406f81b701f806e40dd00e2⟩, ⟨0x7c83c01c20d806802e015209804302040fa041,41,0x9f00e60070062801e03c400c401b802400500080053003c026005ec0c080e200d807a006f00ee03cc07280de80f200f603f403e007f027601900ec807900ec037c0db80fc00f406c807c8124⟩, ⟨0x3e41e00e106c03401700a904302040fa041,16,0x9e03cc08c010903d2038806e80f200f404c009d81d9024806f407e81e6⟩, ⟨0x10007883a01c20d806802e01600a904c82180e0028,5,0x4c01e604600848124⟩, ⟨0x3e41c20d806802e01520a004302040fa041,68,0x1002340218037006202280870028004c004c09a811d00d802540a880e702b8035c080813a02e205bc0dc01cc033002d002480f7032606340dc81dc01aa050c06d80d602ec03bc05500ed01dc032403b003c01cc019007e01b201f206040e501bd024801fc03c8020001a07ac0f501e600f603f403e01300276076403d00f2⟩, ⟨0x1bd7d20679c35c10007c83ac1d00d806002b415208e04402180b804101e00b4050019,16,0xcc00c803c0031006e0090014006c009c040409d0172007806c80c081b5⟩, ⟨0x1f20e106c03401700a904302040fa041,38,0xe1812202de07b40db01b8037207300e3018e0094012c088810a03d800800f581ea03cc03b8053007601cc0190098013b01f2072803d807c037a03f4092007f03b201e403d00f2⟩, ⟨0xf906c03401700a904302040fa041,49,0x6e005601b00d6008a02900698010810b0212035c068004a028002e807b01b8038603600dc81da017602f005600ad00fa07b80c1817b02f8072807700f200f401e40730064027601fc0ec81b701f806f403d80fd00f806c807c8124⟩, ⟨0x6c2f5361f10a404001f20f107403941c00d906402e016a0ad05202600c0049,19,0x2340490082022c021c0a60126015005200a000c2014a06e405e01a4033c069c0d601a6⟩, ⟨0x3e210007c83c41d00e006c83001700ad054826010c07d0300104050019,32,0x5201c401c012e00ee02e80f8008a0216041402a812900d801b801e00fc01fa06c807c8124014a02b00bd8181030602b80dc01b9017801580c501a8⟩, ⟨0x3e41c00d005c02a410c08103e8104050019,48,0x3401b000b8086015204a40e1008a0094014008d0119021207c40c501a80014002c07900a601ca01a401e007a01cc04ec03f81d901f801ec03e01b201f2049005281ef00fa03f40568186015c06d405601b8037202f003c8056⟩, ⟨0x1f20e006802e015208604081f4082028,44,0x288053c09481ac035201400d301a401a205b800500ba001c012808d0119021200800f9005601e401a401e007a01cc04ec0ec80fc00f601f007c812403de01f405680bb01fa03b80da80ac037006e405e0079⟩, ⟨0x6c2f53610007e03e41e40f107403801b20d005802b414409904301c00c0029,34,0x5400830184021c0488093023e03d80cf819a0348044009f00d4012a02380e100a40114017408d011b023206dc0da01b201f202940568183015c06e00dc80bc⟩, ⟨0xf907003401700a904302040fa041,35,0x2900b100180140007400a8072004e00800fa01f3036606d40bd80bc015801f405700ee01e400f003d007901cc04c009d81d9024806dc07e007b01fa01f005281ef⟩, ⟨0xd6383841b20d4064028813008603c0150070020,8,0x7202280bd81b8037c028404f009f⟩, ⟨0x3617a9b07c83c41c20d906802a414408604081f4082029,53,0x167024e0540043816000f0020c016002d006e04a80a000c300b806940d181bb03000704017008b0144034807801be037e06080bd017b02f200ec0fb002701da03200790076020600f003d013b00fe07640db81bc00f601f00b28157004004700808163⟩, ⟨0x1bd60e703fc1e20e1063023810c04e,2,0x4b8096⟩, ⟨0x8c84001f20e807083641a00b805682a410c07d038015c0aa028,42,0x18004000a000804081f8009001480800108011006280ca019b009404a806181a803460704017008b01a4038407801be030405e00bd817901da032008181bc037a03f40ab8020001a04700808163⟩, ⟨0x37ac0f906802e015208604081f40aa041,42,0xa78149029001c0035802900dc06b001d01f9034c07dc0dd81c10116028806900e101e006f80df80ed01e4040c01e007a0276076407e0124037a01ec07e807c014a05940ab8163004004700fa81ef⟩, ⟨0x3c01c808003fc1d00e106c035c1aa0a9051026010c07c03000d405a029,17,0x1370114027004681c0012a057005380b902cc03b008181b8037203ac07880fa⟩, ⟨0x11087803901b60cb04001fe0f207403841b00d506002e016e0ac054828813c09804301f00c0041,34,0x9c008a024400a808980a401ea07ec03c0034039001b402b00b8035e018809d8069007805cc08b8020030203b008181b5036c06e00dc80eb01e203e40db80fa⟩, ⟨0xd8584001f20e106a83241700b505682a40fc07c,4,0x1d205540b180ea⟩, ⟨0x6c2f537a3f0e705c01da0e506f03401940c805682380fc07c032014005e029,10,0x4c00cb00d0026c02f00be028003280dc80eb⟩, ⟨0x6c2c1fe0f906a83401900b705a82a413008603e0180082029,82,0x328010017c021c00a013f025001840ff006702720488060808d025a04b80ac009502080570053810f0222042805c80b202cc029001c81b1004e017c01e0173004005ec0c2818701d8040c0da81b6036e03e80da01b201f2062c0c60199031206700d30130011406e00dc80eb028c04a40fe01a0035a03e00c881880354065c0d601ab029c0524075007e0266058c0b500ab02ee03a00788102⟩, ⟨0x36160ff07c83541a00c805b82d415209804301f00c0041,58,0xb4003502b004e403200b5016002c40968122035e0134028805500a601580ff803c02e6045c076010301f403e40c581990312063c0ce0130011406e00dc80eb028c04a40fe01a0035a03e00c881880354065c0d601ab029c0524075007e0266058c0b500ab02ee03a00788102⟩, ⟨0x1b0b07f83e41aa0c805b82d415209804301f00c0041,60,0x22a054008a014101fc00b0016812d025c0178066010400a805740b0810d040004a40a30020030603b008181b3036a06d807d01b4036403e40ca8189034404c00fe01a0035a03e00c881880354065c0d601ab029c0524075007e0266058c0b500ab02ee040804500e8037006e407580f1⟩]
def os : List (Nat × Nat) := [(462,0x4b810007c83c41d00e406c034010c07d03c01c00c0041), (463,0x12e03e41e20e104302040fa041), (464,0x4b80f907403941c20d006002e01600a204402180c0018), (465,0xdebebd348025c12404001fe0f907803a01ca0e106c03501920be05c02c015208603e8180082029), (466,0x9702000f907903c01d00e5070836017c08603e81c00c0041), (467,0x49223106c03401700b005482180fa041), (468,0x23107083601a00b805802a4132086), (469,0x1bd7d2009704621b60d406581fe0f907b03a01c20d806802f81700b0054829813c08603e8180082038), (470,0x68533ce25c09602c40d806502080fc078029), (471,0x9701f20e104302040fa041), (472,0x1bd7d85ea6c1e20e0068828810c0740360180082029), (473,0x4b80f904302040fa041), (474,0x5202500fc07c83c81d00e006c03401700ad0548218102070030010405a029), (475,0x25011808003fc1f20f207883a01c20d806803201700ad05482180e0068030010405a029), (476,0x2000fe07e03c81e20e506802b4152070), (477,0xfe07c83c41b00d006402e015208604081f4082029), (478,0x12c83e41e20d806803201700a904302040fa041), (479,0x4001f20f107283841a00c905c02b4152070), (480,0xdeb83c41d80d806482d01600a904c0218102074034816407803801a80a404000e), (481,0x9641f20f106c03401700a904302040fa041), (482,0xdebe9002000ff07c83a01ce0e106c03401800b805a02c015208603e810407e038), (483,0x9641f20d806802e01680a904302040fa041), (484,0xdeb84001f20f007403981c20d806802e016a0ad05482180e006002080fc07002d), (485,0x1bd708003fc1f20f007403841b00d006002e016a0ad05482180e006002080f007002d), (486,0x3e41c20d806802e015208604081f4082029), (487,0x3fc1f20e807083401700a905202640c0028), (488,0x1bd707f83e41e00e807083601a00c005c02d415a0a904302040e006002080f005a028), (489,0x7c83c01c20d806802e015209804302040fa041), (490,0x3e41e00e106c03401700a904302040fa041), (491,0x10007883a01c20d806802e01600a904c82180e0028), (492,0x3e41c20d806802e01520a004302040fa041), (493,0x1bd7d20679c35c10007c83ac1d00d806002b415208e04402180b804101e00b4050019), (494,0x1f20e106c03401700a904302040fa041), (495,0xf906c03401700a904302040fa041), (496,0x6c2f5361f10a404001f20f107403941c00d906402e016a0ad05202600c0049), (497,0x3e210007c83c41d00e006c83001700ad054826010c07d0300104050019), (498,0x3e41c00d005c02a410c08103e8104050019), (499,0x1f20e006802e015208604081f4082028), (500,0x6c2f53610007e03e41e40f107403801b20d005802b414409904301c00c0029), (501,0xf907003401700a904302040fa041), (502,0xd6383841b20d4064028813008603c0150070020), (503,0x3617a9b07c83c41c20d906802a414408604081f4082029), (504,0x1bd60e703fc1e20e1063023810c04e), (505,0x8c84001f20e807083641a00b805682a410c07d038015c0aa028), (506,0x37ac0f906802e015208604081f40aa041), (507,0x3c01c808003fc1d00e106c035c1aa0a9051026010c07c03000d405a029), (508,0x11087803901b60cb04001fe0f207403841b00d506002e016e0ac054828813c09804301f00c0041), (509,0xd8584001f20e106a83241700b505682a40fc07c), (510,0x6c2f537a3f0e705c01da0e506f03401940c805682380fc07c032014005e029), (511,0x6c2c1fe0f906a83401900b705a82a413008603e0180082029), (512,0x36160ff07c83541a00c805b82d415209804301f00c0041), (513,0x1b0b07f83e41aa0c805b82d415209804301f00c0041)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 462 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x296147ca2a4eb25892b895a4a424e124491448623a11447ca3e31e60ef07663b21d68ea06f83711a80c306103071818c005dc2a114f895c45a22c10788243f61fa0f9078037a14909f84d024a12008783881c00d706a831416009d03f01a40c205a02580f8060022 else 0x51f28bd44aa1750aa81d3f09574a8a4f920e8fc47c23a115a8a944b22090de86b413a05cfd67cc3db1e94e786f737a9bc4dbc6bb3569a4cd0266a3329938c686163069758ba25d02e79734b905c52e096f0b725a72d31690b2858c2bc95c8ac25522a894f8a6c535) else (if page<3 then 0x71938c1b62db06d7b6a9b50d9f6ceb659b14d886bcb5d5ae2d706afb529a92d486a2b4e1a50d2268a344da12cd4669b34597acbc65cb28992ec96629b119846c1b60bafc5750b985cb2e51704b7c599ab3d598ac755e2ae553ca8e540299d4c6a54527292d490a42 else 0x81540a6045021810406a03301580a404e012ff77fb3fd1fdafeb7f53f99fc8fe17f03f61faefd67dcbec5f42f957b43d99ecaf627b0bd81ebaf5a7a9bccde62f30797bcade50f0a7813c05e00eff77e3bc5dd2ed97643af1d74ead74a3985cb4e5872ab945c9ce3d)) else (if page<6 then (if page<5 then 0xa06502a7f53f99fbcfce7e33de9ed4f627a93c89e34f0e7773b79da4e7a73538a9c4cdbe6dd3619b04d7e6a9338998ccae6532cc9634b125852b895bcad656527d93849ae4ad24291b48ce38f1928c445ca2ab1548a6c52a291141897c4ba23d11b81ac0ca05d02c else 0xb15d87ac2f60aafbd7d6be95f1af25782ba75c6ae1d702b7f5bbadcd69ab39595ac8d622af1577ab8558eac355baac5556a8d53fa9e54e2a6f52ba94d4a2a4151ca88542aa134eba7353969c74a0a4151fe8eb473a38d1a28c9450a27d13687b43aa14d06682940d) else (if page<7 then 0xbe5df2af8d7c5be25f0ef817bebdedeeef717b7bdb5ed6f577a9bd1de72f3779abcc5e5ef1978bbc55e26f11787bc35e0ef05773bb25d86e9774aba3dd0ae79739b9c5ccee6572fb8e5c66e21705b80dbfadfb6f9b79dbc6ddf6d6b5ad9f2cd5661b2ed96ac95648 else 0x33639b0cd7e6b73599a9cd3668f333989cc26497241838))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6092 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6092 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6092 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6092 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6092 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6092 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 448) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg448 : ∀ k : Fin 1, 6159 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 6209 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (448+k.val)-6159) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 448 ≤ i) (hi : i < 449) : 6159 ≤ seedRef (i) ∧ seedRef (i) < 6209 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-6159) := by
  have h := origin2Pg448 ⟨i-448,by omega⟩
  rw [show 448+(i-448)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6159 ≤ i) (hi : i < 6209) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-6159) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6159+(i-6159)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-6159) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg449 : ∀ k : Fin 2, 6395 ≤ seedRef (449+k.val) ∧ seedRef (449+k.val) < 6455 ∧ seedMask (449+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (449+k.val)-6395) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 449 ≤ i) (hi : i < 451) : 6395 ≤ seedRef (i) ∧ seedRef (i) < 6455 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6395) := by
  have h := origin6Pg449 ⟨i-449,by omega⟩
  rw [show 449+(i-449)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6395 ≤ i) (hi : i < 6455) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6395) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6395+(i-6395)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6395) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg451 : ∀ k : Fin 11, 6521 ≤ seedRef (451+k.val) ∧ seedRef (451+k.val) < 6578 ∧ seedMask (451+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (451+k.val)-6521) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 451 ≤ i) (hi : i < 462) : 6521 ≤ seedRef (i) ∧ seedRef (i) < 6578 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6521) := by
  have h := origin8Pg451 ⟨i-451,by omega⟩
  rw [show 451+(i-451)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6521 ≤ i) (hi : i < 6578) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6521) := by
  simpa only [show 6521+(i-6521)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6521) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6578, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs449 : i < 449
  · by_cases hs448 : i < 448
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
  · by_cases hs451 : i < 451
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh9]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State9]
  by_cases h : i<6578
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6578 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6578) hj
    change Sat f (wantedMask (i-6578))
    rw [q]
    exact outGood f good _ hj
