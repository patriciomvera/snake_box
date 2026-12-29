import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0x6f5c0aa0440120074010005, 0x16005, 0x6f5c0ca0550120064018005, 0x5401a005, 0xb401a005, 0x13401a005, 0x6f5c0a002d014808001c005, 0x26005, 0x41204401680a4028005, 0x37ae06502680a4028005, 0xe806402a005, 0x2a806402a005, 0xdeb83a01b00cd05481c4030005, 0x685416803b01c0090032005, 0x37afaf406a03380ca0610288090032005, 0x37ae06502680d4032005, 0x6f5c1300790328154032005, 0x6f5c0c204f01680a403e005, 0x46005, 0x3280a404a005, 0x12400d404a005, 0x9401a007003501800a404c005, 0xdebec2c4b20f0073039019806102680e8052005, 0xa802580ed05880f005a005, 0x1ac8d4d853019807d0328184088005, 0x32813408a005, 0x32815408a005, 0x10e831814c096047022010e006, 0x22907403601920c6053025810e006, 0x1b80a404e007, 0x23009802c00dc06a0220100064014008, 0x6f5c0a00300100038018008, 0xdeb8a800e20610100038018008, 0x6f5c0a002f010007c018008, 0x37afac8d4d823c10e0710180080018008, 0xdebe84811e0870280080018008, 0x8c026007002000c8058028008, 0x8c02600b002000c8058028008, 0x12404600ae0380100064028008, 0x8c02600b0038010006402c008, 0x9402a00700300148098048008, 0x290110048014009, 0x66e8032009, 0x6a68130009, 0x42a03a00f007002400a, 0x337400b, 0x11a00d, 0x6f5c0bc03e010007c02c00e, 0x3780bc04e00f, 0xa200f, 0x11e00f, 0x3374013, 0xaa01d00b805702a8110032014, 0x2a80d4032015, 0x12a015, 0x2b80dc032017, 0x12e017, 0x1a9c0600260080018, 0xcdd026010c018, 0x6630130018, 0x6798130018, 0x6a68130018, 0x492018, 0x35e9ac708c03581a809801a80a4040019, 0xd4d050018003e01e00d4040019, 0xcdd046013005802a80e0040019, 0x104042019, 0x184042019, 0xdeb0300042019, 0x4a015006701a80b4052019, 0x19ba12402a010c06802c00d4052019, 0x1c80dc052019, 0x2080e4052019, 0x1ac7d1f07e02000f006c03541700a903800e4052019, 0x3c80e4052019, 0xdebec2c1f00e405481c40d40660320184052019, 0x1c80dc06a019, 0x2080e406a019, 0x66e82300980308154070019, 0x3081640aa019, 0x3081640ae019, 0x358e1f807803841700a903801840b2019, 0xcdd663403c01c, 0xcdd663413801c, 0x679813801c, 0x50018004101f00e005a01d, 0x2080f405a01d, 0x7601d, 0xcdd663413c01e, 0x2080fc05e01f, 0x7601f, 0x33ce0fd06002b807e01f, 0x13e01f, 0x37afa9b15003c011e08703080b4052020, 0xa0030010007902080dc05e020, 0x50018004101f00f0070020, 0x7082040c2021, 0x19e805102600c2021, 0x42807203501980c8022, 0xcf466ec144022, 0xca023, 0xce023, 0x331c023, 0x6f5c0e806c0340194088024, 0x1a80b4052025, 0xdb302a010c028, 0x5c02a410e028, 0x6a01d00b80548298110028, 0xc405a029, 0x1c4062029, 0x3c80e406a029, 0x3c8104072029, 0x5481a4072029, 0x37afa9b12c87381e00e1066032810e0710328184074029, 0x36161700780398152080038819409e029, 0xb802a410007103601940a0029, 0x6b23429a120d705c01e00aa054821c100071034019c0a0029, 0x15005c010007f038819c0a0029, 0x6bd75362590e705c01e00e4070833019408704001c40a0029, 0x3881a40ce029, 0x3c81c40d2029, 0x1af507801c40d2029, 0x1b0b07c01c40d2029, 0x36160fe07e01c40d2029, 0x5882a414e029, 0x960152029, 0x19e705702b005c02c, 0x1a1405702b005c02c, 0xd0a679c15802c, 0x6a6815802c, 0xd0a679c16202c, 0x4ba02c, 0x5c01e008003881a009a02d, 0xd8583f81f80f003881a00c202d, 0x3881b40ca02d, 0x68533ce1ae0d502f81580a9053023810e02e, 0xd0a679c35c0ee055029811c02e, 0xd0a679c15c02e, 0x6202f, 0x3f81c40de02f, 0x1b66d2002d010c034, 0xd20684c168034, 0x6854168034, 0x68f8168034, 0xd4d6900168034, 0x1bd6d2002d810c036, 0xd20684c16c036, 0xd4d690016c036, 0x690337413405a0260076038, 0x9640d2039, 0x172039, 0xd4d07002000bc05c028008003a, 0x1a9cd1f830008003a, 0x6f5f5340f006682e01520a6050023811a08703881940c203a, 0x42807e03e01c80d403a, 0x6f5c1e00c805c02a410e03a, 0x1b66d85e9041d403a, 0x6a6b47e03a, 0x6a7348203a, 0x7a03b, 0x7e03b, 0x37af9ba07c82e415203b, 0x33cc03b, 0x6f5b72603b, 0x34819e705b02b808203f, 0x17e03f, 0x1c907e83e41d00d806082e0140040, 0x6904180040, 0x6a68180040, 0x4081c40c2041, 0x1b0b07802040c2041, 0x1a40ca045, 0x1b40ca045, 0x18a045, 0xd6307201d00d8044021c09c048, 0x192049, 0xec07403841aa0cd064823011004c, 0x1d80e106683101600a004e823811004c, 0x11083b01b80d0067033411804c, 0x7301d80e1066832813a04c, 0x1d80e106c03541a00cd064831816204c, 0xd646a6c19804c, 0x6b1819804c, 0x1840a204d, 0x96419a04d, 0x7703a01bc0d8067832410e04e, 0x1dc0e806c033c1940c9063023811004e, 0xd646a6c19c04e, 0x1840a204f, 0x5c01e008003881a00ce04f, 0x5c01e008003881b80ca050, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0x1b0b07802000d6050, 0x2e00ef07682000e2050, 0x7081840be051, 0x1c40c2051, 0xd7a6b1c1a8054, 0x6b241a8054, 0xd7a6b1c1ac056, 0x1f40da05d, 0x1ba05d, 0x4b217003e81c40ca061, 0xa802e007903881b80d0061, 0x36160e607202040e2061, 0x1b9307c02040e2061, 0x37260fe07e02040e2061, 0xd7a83c0102061, 0x8083841be061, 0x9741c2061, 0x9941c2061, 0x1b66d8581a80cc064, 0x6bd40cc064, 0x6bd41c8064, 0xd9c6c2c1c8064, 0x1d40da065, 0xe6065, 0x36160f807801e00e0066, 0x1ce067, 0x37ac06b, 0x1f40ea06d, 0x1da06d, 0x1de06f, 0x6d941f80f207801f00e4070, 0x358e0f807903c00f0070, 0x4001e20ec07403401700a90530290110070, 0x1b0b0808384182070, 0x36ca10107c83c81c2070, 0x1b0b07803981c8070, 0xdb283c01d6070, 0xd8583cc1e0070, 0x1b0b07f03f01e0070, 0xd9cec2c1e0070, 0x6d9c1e0070, 0x6d9b616073, 0x6f5b726073, 0x1ea075, 0x1b0b07c03981c8078, 0x1b0b07303900fc07c, 0x6bd40fc07c, 0x202081, 0x3724086, 0x11183841a00b00470230110087, 0x2a4112087, 0x116087, 0x88c1a00af0548280118087, 0x11183841a00cd05682a411c087, 0x25c11e087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x31c11e087, 0x33c11e087, 0x126087, 0x5b827c12e087, 0x6b827c12e087, 0x1140278138087, 0x146087, 0x5782a414e087, 0x7382a414e087, 0x31c14e087, 0x37ae1a907802e0152087, 0x67832418e087, 0x6b832418e087, 0x73832418e087, 0x8881d00e706c0340192087, 0x6a6b376087, 0x8801a00b00500238118088, 0x8c41a00cd060827411c088, 0x12406601b00b8050026412c088, 0x6a01d00b805802a4146088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x2a4132089, 0x22304f027012408a, 0x231070828412408a, 0x22207403601a00c9063028812408a, 0x88c1b80bc050027412808c, 0x8a01b80bc050027412808c, 0x11e08d, 0x2b413a08d, 0x33413a08d, 0x5682ac14a08d, 0x96435c0ee07382bc15408e, 0x16208f, 0xea03701b00d50690334192094, 0x7501e80dc06c03541a4094, 0x19406a02d0130095, 0x2fc13e097, 0x37c13e097, 0x492098, 0x6082e4152099, 0x7c82e4152099, 0x7c8304172099, 0x7c8364192099, 0x7e82f416a09d, 0x70837419a09d, 0x70837c19e09f, 0xf004001c20de06e03601a00a0, 0x6a681c20a1, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x14a0a3, 0x14e0a3, 0x1d60a3, 0x1e60a3, 0x5a82b41520a5, 0x7682f415a0a5, 0x8741ec0ee074039c18c0a6, 0x4b20a8, 0x3c41620a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x10007c83d01b00d006483181700a9, 0x7c83041720a9, 0x7201d00e106c032418c0a9, 0xe403e41d00d506803341920a9, 0x7c83a41920a9, 0x7c83a41ca0a9, 0x7c83a41ce0a9, 0x7c83c41d20a9, 0x6a81580ab, 0x3d80fc07803b41c80ac, 0x3dc0fe07803bc1cc0ae, 0x1620af, 0x77839c19e0af, 0x1820b1, 0xfc03f41f20e807083601700b5, 0x7c83041720b5, 0x7c83041720b7, 0x36cdb0b0fc04001f20ea074035c1aa0b8, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907b03a01b00b8, 0x3f41ea0bd, 0x6a83341920c5, 0x3841a20c9, 0x7281980cb, 0x72819c0cb, 0x7083741aa0cd, 0x7481ac0d3, 0x7e83841ba0d5, 0x7e83e41ea0d5, 0x7c83dc1ce0d7, 0x6bd41cc0e4, 0x1e60e7, 0x45010107c83c81e20ea, 0x4041fa0f5, 0x410119, 0x420119, 0x42a119, 0x37ae119, 0x422129, 0x37ae129, 0x37ae12d, 0x41a135, 0x418141, 0x37ae141, 0x37ae14d, 0x37ae155, 0x37ae171, 0x442195, 0x450195, 0x45a199, 0x4521a9, 0x4581a9, 0x4461ab, 0x4461af, 0x4421b3, 0x4461c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4461cb, 0x4461cd, 0x4461cf, 0x4421d3, 0x4421d5, 0x4461e1, 0x4461ed, 0x4461ef, 0x4501f9, 0x9704b0248, 0x542259, 0x337598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x36c9b0b, 0x3725b0b, 0x37adb67, 0x1b0b07802040f2061, 0x1bd7d4d68485400e4066023c10e0710338184052020, 0x1bd7d6409641e00e6072033819806102700e8052005, 0xdebeb2353625907803981c80cc03080e8052005, 0x6f5c1e00b8054826410e03a, 0x37afb0bd4d67984900f007403981c80e106c03301920b0054821c1000710328130052019, 0x1af4d63e6eb31a0fd070837402a005, 0x1b0b07303900cc064, 0x36ce1c907c83c81d00d806082e0140040, 0x6c2c2e00f0073039015208003881a009e029, 0x3a01c20d806a83341920b0054823010e04c, 0xdeb83c01c80b8054821c0c003a, 0x1bd7d4d03c01ce0e406602e015208f04381c00cc03a, 0x6f5f535a40d0906a01d00cc05c02a414c087032818409a019, 0x6c035419a0c9047822010e04c, 0x6f5f5e9a9bd20679c3500e806a03301700a9053021c0ca061, 0xdeb83c01c80e005c02a410e03a, 0x37afa9acdd0a801c209804001c40c204101d00a402c005, 0x80039c1c20d806a83341920b0054828010e04c, 0x6a6b4241400588200052019, 0xdebec281e00e405c02a410e03a, 0x6f5f5359ba04c01e40e206101d00a4040005, 0x1bd7d8583c01d20e407083241520980438184074029, 0xdebee4f53423111188743f01b20d403a01ce0e106c03401980c605c02a413008704001c40c203a, 0x1bd7d85ebd358e0e807383901c20d806482e015209804381c40d40640308080032016, 0x37afb67d85ebd358fa40d0989904b8248074039c1c80e106c03241700a904381e00c804d]
def ts : List Step := [⟨0xdeb83c01ce0e406c03301700a904382000e203a,79,0x6401a00720118024408f013601ec044c042008601c40220067807c035c061c02001ad0078007c012002600ca06200c50009014402e40c7019001ae01e803a818d0358055408280f7000400b400b0005001600040c2808102ca05b0084812601aa03580c9807101bc041c0be817302f604340aa017602f405d00bb818302f2050008601ab033201b804f81a5018a03200d001a9⟩, ⟨0x1bd7d4d088c3280e106c03341920a9052828013008f0438140052020,23,0x4640918137026c02dc0960085022c055800501a301f8040008d803601f0040400080f702f805ec05e0081⟩, ⟨0xdebea681e00e707203601700a904382000e203a,48,0x33a02b002780d7034c027401e00f6003e06c008981a80312028408700f7000406140408169021203780ae8107021a05500bb016d02ee045c0bd0140021803e008080c50190011c00801af000206ac0d481a50332027c03701a0⟩, ⟨0xdebec2f58e24811188741e00e8073838419a0c6054823c10e0800388184052019,35,0x32c015015b00fc01f403a01380186031807080b7000e04580ab002401f8040001b00f8020200b400b0005001600040c2816302d80320083817c02f602f00408047⟩, ⟨0x1bd70d703c01ce0ac05502a413808e04001c40d406503080e805202400f0064018005,22,0x47809e010400c002c000e023e000c04500e2016001dc06100ce01b802040168016000a002c0b600c8⟩, ⟨0x6f5f617ac7074039c1c80e106c03241700a904c021c0e206a0320184032016,3,0x6b406c8047⟩, ⟨0xdeb88a035c0f007383341580aa054823811a08704001c40d406503080e8052019,7,0x1800d98104023a00c800b8001⟩, ⟨0x8c02600c205500c8058010005,4,0x52003c0298047⟩, ⟨0x6f5c1e00e707203601700a904382000e203a,58,0xc500830144023c0c700f3019403240db00b4036a047c04500e101c401dc06100ce0368051801e00fa003e06c80c681b1002002f00d780c501ee0008040802d002c0014005800102c605b009300c8020e05c80b9810d02a805d80bc8140021806ac0d481a0033201b804f81a5⟩, ⟨0x37ae0f007383901b00b8054821c0e203a,43,0x10c049818d013800f404d80aa02a405680a6018e01a4056c0a8819002a004f80688064015a034c07a01b70306045c0bc817a02ea0500086810c01f004040b18154032606ac0d481a50340066404f806e⟩, ⟨0xdebec2f53424807803a01cc0e407083601980c9054821c0e206101d00a4040019,32,0x2f6055408c00be021403880cb80c4032c030403d819c0334006807c0101020a000407b8185010205b00aa00c8032005700c381a8031202840680169⟩, ⟨0xdebea683500e8070836019a0c905c02c0152098047821c0a0020,17,0x16e03600080089811801f603f407f80f80202041407b8002000201b80aa012f⟩, ⟨0x1b0bd4d03c01d00e607203841b00cd064831815208e04381c40c2029,13,0x8900fe0214098013101f405dc08c014001f004040828154⟩, ⟨0x37afa9a11183c01cc0e406682e01520a6047021c0e203a,31,0x1e003d819c028c027407d00f602e605c807b816c02a8027c064018a014406380c8015c025e06940d40189014203400d001a9008206640b4806e⟩, ⟨0x6f5f5340f007203601700a904381c40ca03a,62,0x1c000f019a032c06480b60164043c070807601b6027403b816b02d802cc09780bc0102042c085014101e206a80338016000202c408a0178037804200dd81ba0350062405080d002d2032008481b9008201940c4018a014406380c8015c020a04980dc0154035606a40d281a00332027c03700f7⟩, ⟨0x37afa9a07803901b00b8054821c0e203a,61,0x38001e038006600cb019203c805900c300f2030403d819c037a02c40a0811402f006f00858108037606e80dc81a801e206240d50041014203dc0c2808102d205ac0b60109016604980aa01ab034a027c03700c801a006a40338016000201940c4018a014406380c8015c037006800828199⟩, ⟨0x6f5f617a9bcdd03c01cc0e406c03341920a904c023c10e07103080a4040019,17,0x74008a014c0cf00c9017e068c08000f702c605b0068019002b8063405e0081⟩, ⟨0xdebec2f5360f007403981c80e106c03341920c6054829813008e04381c40c2029,47,0x2d408b00b802a604b405e80c901c402fc0db00c4033c00f00a3807f022e007c098013101f406040bd017602ee04600a000f80202041407b8002005a0058002800b02c605b00aa00c801a006400ae018d017802040080001⟩, ⟨0x361617007803981c80a904001c409e029,4,0x33801ec03b019e⟩, ⟨0x1bd707803901b00b8054821c0e203a,47,0x458096811d017a03d80a40131010004180c10177038004600a0010a017e07040df8010033006f8032806703100628051018e032003400ae01b801f0040408280f7002c0004040816c02a806ac0d481a50340066404f806e⟩, ⟨0x37afa9a07803901b00cc05c02a410e03a,52,0x1cc02b0026804c019200ac0db003c00aa007c05d01a1034403dc001002d002c0014005800102c604240c880de020e0368076017600ca06200c500a001da03a40c90105030605e40a0010c01d007080d581a9034001b804f81a5008206640c480a1⟩, ⟨0x37afaf4d4d06a01d00e106c03341920b805802a413008f04381940c2020,11,0x480dd01a3020003dc00b8001008202f0040806e⟩, ⟨0x37afa9a07803901b00b8054821c10003a,56,0x9600a004b800e0204016008b011d007803d800f81c4038606a00c381890082028407c010101ee00080168016000a002c000816302d204240c88107021a055006d00ec02ec050008600e8035601b804f81a500ca06200c500a001da03a40e10192035206800828199⟩, ⟨0x6f5f48022811183f41b80a004a023c10e05001a0080018008,9,0x12b0234024408b002701f8046c07c0101⟩, ⟨0xdebeb1c1fa0f007203601700a90438134074019,61,0x13e02b4039c06e804e005600f000f81c602b20324003001300aa03dc001002d002c0014005816301d4064406f0107021a055000b817600ca06200c500a001da03a40c90105022e05e807c0101030605e40a0010c01d006ac0cc809f034a002405d81a00074003406d00ec038406a40370001⟩, ⟨0x1bd7d0a679c11e0870280080018008,5,0x8e011a008c07f0036⟩, ⟨0x1bd7d646a6f4299e7cc6888c1ce0a604f023410e06102800a404000c,24,0x17e052800a808c011a02100a300250238017008b00f8020205c80b98067031004140e4002d002c00140058001⟩, ⟨0x3c01d40e903f41c20dc06c03541a00a004f825c128087,6,0xaf8122025c05600928103⟩, ⟨0x37afa9b07803901b00cc05c02a410e03a,69,0x8d01f200940e4805c0394007c0e4019b034800fc02001c701c6007001d001d001a02ec00480b901ee00080168005001605a808480ea01dc041c06d00ec032006440c0010d02a805d80338016000201940c4018a014003b40748192020a05fc0bf0177022e05e80a0010c01d007080d581a903400664037009f034a03e0080818d⟩, ⟨0x6f5f5360f007203601700a9047821c074019,60,0x27c03c0073806b01ba0264070801e0028011405b80c9022c05580d180fc020003e008080f702c603a80c880de02f805ec0868154002e03680760067002c000403281880314028007680e90324041405e01cb010201540c6818302f2050008600e8038406ac0d481a0033201b804f81a5⟩, ⟨0x37afa9b07803901b00b8054821c074019,55,0x5600a780e7024203740ab804e007403240158029036c00f000f81cc00aa03dc001002d002c0014005800102c603a80c880de020e05d803281880314028007680e9032404140bf817e02ee060c0bc8140021803a00e101ab035206800cc806e013e06940c681cb⟩, ⟨0x37afa9b07803901b00b8054823c10e03a,54,0x8c8123026e04d805b812c010804580ab01130346018407e01000240046c07b81850212041c0be017b021a055003281880314028007680e9032404140b68177022e05e80a0010c01d007080d581a90340027c0d280f8020202f00e5808100dc01000e68199⟩, ⟨0xd85eb1f48014007803a01ce0e106c035419e0cd06482c015209804b821c0e006102700b4052018,40,0x1500164039814a0204039001e80bd00ae045807380e601a804740d3819f032403a80868154031c06400c880ed00ce06200c50105002c000408b817a0280043007c010101780204020003f⟩, ⟨0x1bd7d85eb1f4800f007403901c20d806a833c19a0c905602a413009704381c00c205e02700a403000e,36,0xbe00cc02b005a028e006c01e80b8029605240e7818502cc05a40860181021a03a00aa018e032006440768067002c00040328188020a02f0040803f010801000c5003c⟩, ⟨0xdebec2f537a4007803a01c80e106c03341920a904c023810e0700308144052018,51,0x174045803d01520440019805700ac001000f00c903a002fc06380c0006a00b4002800b02e405cc00b80da01d806380c8019101da05e8033801600ca06200c50105031a010001f80fa021a055001e001f02ec050008380f70004000408600e8⟩, ⟨0x6f5f617a9bd2003c01d00e707083601aa0cd06482c0152098047021c1000700308140052018,48,0xc4025804580e4007a040809200e701cc07240d3819f02d20648075017202e606380c8019101da01940c40105022e05e807c0101031a02f0040803f030e007c0bb0140020e03dc001010c0010021007d010d02a801000c50001⟩, ⟨0x37afb0bd4de9001e00e807383841b00d50668324152098047021c1000700308140052018,36,0xac0168012801b007a023405c014b029207480168005001606140b3010c031c06400c880ed00ce00580328188020a02f0040803f0010021007d010d02a801000c50001⟩, ⟨0x1bd707803901b00b8054821c10003a,56,0x1f2023408e802500ae0158002001e0192074c0e88008010803e80e7003f008007340e5818d038a00b4002800b032204340aa001701b403b00338016000201940c4018a014003b40748192020a045c0bd0140021803a00e101ab035206800cc806e013e069407c0101⟩, ⟨0xdeb83c01c80d805c02a410e03a,33,0x1cd015800f405500eb02a003740ca80ae01e807500c1811702f205e80c701400320043006f019101d003b40e100f8020206ac0d481a50340066404f806e⟩, ⟨0x35ea023,3,0x3600340069⟩, ⟨0x68541820b905480ec032005,7,0x600088092024c049c09d809a⟩, ⟨0x34820c001f00f006a019,6,0x318051008c02ac0b4818c⟩, ⟨0x19ba07c82e415203b,24,0x8805a00b38098012206340c78193014e012001f818c014a01580c380a60148028c02f005b027e04a009e009a⟩, ⟨0x36160f907482a40cc064,3,0x6700a18144⟩, ⟨0x6a682300f905c82a410e058,15,0x880230097008200bc0560094031600580028001027e04f4094013c⟩, ⟨0x7c83c41d80d0054828c132070,12,0x1ca05780b80112026a04d00998132025004540a2813a⟩, ⟨0xf906482a414c0a004c8258050018,9,0x11102de05c40378042025405080940115⟩, ⟨0x8c02600c205701b80d4032008,5,0x2b0076014002a0047⟩, ⟨0x66e81f20c105c82180c2055,41,0xc000002bc01080660058012401c806c009401c0048006d01de025402980df031806500b2016202c0058c0b08052005c00f803500370062061807a80870308049809c814e029a04a409f809a⟩]
def os : List (Nat × Nat) := [(431,0xdeb83c01ce0e406c03301700a904382000e203a), (432,0x1bd7d4d088c3280e106c03341920a9052828013008f0438140052020), (433,0xdebea681e00e707203601700a904382000e203a), (434,0xdebec2f58e24811188741e00e8073838419a0c6054823c10e0800388184052019), (435,0x1bd70d703c01ce0ac05502a413808e04001c40d406503080e805202400f0064018005), (436,0x6f5f617ac7074039c1c80e106c03241700a904c021c0e206a0320184032016), (437,0xdeb88a035c0f007383341580aa054823811a08704001c40d406503080e8052019), (438,0x8c02600c205500c8058010005), (439,0x6f5c1e00e707203601700a904382000e203a), (440,0x37ae0f007383901b00b8054821c0e203a), (441,0xdebec2f53424807803a01cc0e407083601980c9054821c0e206101d00a4040019), (442,0xdebea683500e8070836019a0c905c02c0152098047821c0a0020), (443,0x1b0bd4d03c01d00e607203841b00cd064831815208e04381c40c2029), (444,0x37afa9a11183c01cc0e406682e01520a6047021c0e203a), (445,0x6f5f5340f007203601700a904381c40ca03a), (446,0x37afa9a07803901b00b8054821c0e203a), (447,0x6f5f617a9bcdd03c01cc0e406c03341920a904c023c10e07103080a4040019), (448,0xdebec2f5360f007403981c80e106c03341920c6054829813008e04381c40c2029), (449,0x361617007803981c80a904001c409e029), (450,0x1bd707803901b00b8054821c0e203a), (451,0x37afa9a07803901b00cc05c02a410e03a), (452,0x37afaf4d4d06a01d00e106c03341920b805802a413008f04381940c2020), (453,0x37afa9a07803901b00b8054821c10003a), (454,0x6f5f48022811183f41b80a004a023c10e05001a0080018008), (455,0xdebeb1c1fa0f007203601700a90438134074019), (456,0x1bd7d0a679c11e0870280080018008), (457,0x1bd7d646a6f4299e7cc6888c1ce0a604f023410e06102800a404000c), (458,0x3c01d40e903f41c20dc06c03541a00a004f825c128087), (459,0x37afa9b07803901b00cc05c02a410e03a), (460,0x6f5f5360f007203601700a9047821c074019), (461,0x37afa9b07803901b00b8054821c074019), (462,0x37afa9b07803901b00b8054823c10e03a), (463,0xd85eb1f48014007803a01ce0e106c035419e0cd06482c015209804b821c0e006102700b4052018), (464,0x1bd7d85eb1f4800f007403901c20d806a833c19a0c905602a413009704381c00c205e02700a403000e), (465,0xdebec2f537a4007803a01c80e106c03341920a904c023810e0700308144052018), (466,0x6f5f617a9bd2003c01d00e707083601aa0cd06482c0152098047021c1000700308140052018), (467,0x37afb0bd4de9001e00e807383841b00d50668324152098047021c1000700308140052018), (468,0x1bd707803901b00b8054821c10003a), (469,0xdeb83c01c80d805c02a410e03a), (470,0x35ea023), (471,0x68541820b905480ec032005), (472,0x34820c001f00f006a019), (473,0x19ba07c82e415203b), (474,0x36160f907482a40cc064), (475,0x6a682300f905c82a410e058), (476,0x7c83c41d80d0054828c132070), (477,0xf906482a414c0a004c8258050018), (478,0x8c02600c205701b80d4032008), (479,0x66e81f20c105c82180c2055)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 431 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2c614bca2c4e126392988fe44421c90a884e4051e50f086a033a1980c586162b414609ec4e2270132898449a24512188d84261e60ea861c30c1800b0050422e11008583f81ec0ec071032418c0b3053829414009d04b024c11e08c04482040e405d01b80bc056001 else (if page<2 then 0x4e2270d3849bf4db26913469a24d026652b69554a5a4ad2468fa46b232d18e83f41ba0410068023fd9fd4f8a7c23aa9d24e6a72a3901c70e2a70536d9b40d9e6c035f1ab8d0867e33d98b8c3861930597c4be05eb2f41798bc05d52e91740b7a5b82da1664b1c58d else 0x7dbbe61f20f6f7a6bd01e7cf347913c7de02f0075db9b1c96e48723b765ba0dbe6deb6a1aaed5269834b5a26cc6662b311984cbd65db29991cc5f62f3145894c035f02f757b2ba15d02e7d73cb5557f2bb15ccad055baa094f6a6a51728b1456a284f7a7b93ba9d6)) else (if page<5 then (if page<4 then 0x9ebcf567a73d09e7cf3a77f3b99dace767353539a0ccf2659311986cc2e5ab2d2968cb4259b2ca9644aa24c1250923c90646d23391747ca3af1c78e2c6e236f1ab8c7c61e30d1838b645722b715a8a7c52a137098831c14209f00c8053ff1feeff07f73f99f8afbb else 0xb8adc42e1f707b835c0adf96dcb635aead3d69cb40da02cfb67cb365936c7f621b0e57e2bdb5ddaee56fab3b59caa75512a83512a81535e9a54d0a6452ea9734ada56529e92b47fa35d1aa8cd455a25510e875430a17d0ba83d41aa0b504a8194009f44f9e7b73d9) else (if page<6 then 0xd4aea3f515a84d3f69ef4f3a78d3be9db4cda45d2068d3461a2fd0fe84b4219f4cdde6a7313985cb2e557291945c9ae4cf265930c8e63db1c98cec50e26b12d88bc33e1670af844c045f62f7b7b6bd7de7af15787bb85d8eebd75db9fdcdee65730b975caee4171e else 0x7a77d39e9bf4cfa5bd29e8bf31f97fcbbe35f0a7833c17dbcec7762bb0dd57e8df3d79b5caae3df1e3715b17d89ec4b61fb0cd85ec2b613b08d83ec1b60bb04d81ebf35dfae7d6f6b1757fab3))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6937 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6937 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6937 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6937 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6937 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6937 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 21, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6937 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 405) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6937 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6937) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg405 : ∀ k : Fin 1, 6994 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 7057 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (405+k.val)-6994) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 406) : 6994 ≤ seedRef (i) ∧ seedRef (i) < 7057 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6994) := by
  have h := origin2Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6994 ≤ i) (hi : i < 7057) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-6994) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6994+(i-6994)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-6994) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg406 : ∀ k : Fin 2, 7258 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 7307 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (406+k.val)-7258) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 408) : 7258 ≤ seedRef (i) ∧ seedRef (i) < 7307 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-7258) := by
  have h := origin7Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7258 ≤ i) (hi : i < 7307) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-7258) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 7258+(i-7258)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-7258) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg408 : ∀ k : Fin 1, 7307 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 7361 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (408+k.val)-7307) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 409) : 7307 ≤ seedRef (i) ∧ seedRef (i) < 7361 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-7307) := by
  have h := origin8Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7307 ≤ i) (hi : i < 7361) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-7307) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 7307+(i-7307)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-7307) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg409 : ∀ k : Fin 1, 7361 ≤ seedRef (409+k.val) ∧ seedRef (409+k.val) < 7408 ∧ seedMask (409+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (409+k.val)-7361) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 409 ≤ i) (hi : i < 410) : 7361 ≤ seedRef (i) ∧ seedRef (i) < 7408 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-7361) := by
  have h := origin9Pg409 ⟨i-409,by omega⟩
  rw [show 409+(i-409)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7361 ≤ i) (hi : i < 7408) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-7361) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 7361+(i-7361)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-7361) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg410 : ∀ k : Fin 2, 7408 ≤ seedRef (410+k.val) ∧ seedRef (410+k.val) < 7461 ∧ seedMask (410+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (410+k.val)-7408) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 410 ≤ i) (hi : i < 412) : 7408 ≤ seedRef (i) ∧ seedRef (i) < 7461 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-7408) := by
  have h := origin10Pg410 ⟨i-410,by omega⟩
  rw [show 410+(i-410)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7408 ≤ i) (hi : i < 7461) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-7408) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 7408+(i-7408)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-7408) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg412 : ∀ k : Fin 1, 7461 ≤ seedRef (412+k.val) ∧ seedRef (412+k.val) < 7515 ∧ seedMask (412+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (412+k.val)-7461) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 412 ≤ i) (hi : i < 413) : 7461 ≤ seedRef (i) ∧ seedRef (i) < 7515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-7461) := by
  have h := origin11Pg412 ⟨i-412,by omega⟩
  rw [show 412+(i-412)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 7461 ≤ i) (hi : i < 7515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh11) (i-7461) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 7461+(i-7461)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt11 (i-7461) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg413 : ∀ k : Fin 3, 7515 ≤ seedRef (413+k.val) ∧ seedRef (413+k.val) < 7578 ∧ seedMask (413+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (413+k.val)-7515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 413 ≤ i) (hi : i < 416) : 7515 ≤ seedRef (i) ∧ seedRef (i) < 7578 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-7515) := by
  have h := origin12Pg413 ⟨i-413,by omega⟩
  rw [show 413+(i-413)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7515 ≤ i) (hi : i < 7578) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (i-7515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 7515+(i-7515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt12 (i-7515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg416 : ∀ k : Fin 1, 7578 ≤ seedRef (416+k.val) ∧ seedRef (416+k.val) < 7631 ∧ seedMask (416+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (416+k.val)-7578) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 416 ≤ i) (hi : i < 417) : 7578 ≤ seedRef (i) ∧ seedRef (i) < 7631 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (i)-7578) := by
  have h := origin13Pg416 ⟨i-416,by omega⟩
  rw [show 416+(i-416)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7578 ≤ i) (hi : i < 7631) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (i-7578) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 7578+(i-7578)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt13 (i-7578) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg417 : ∀ k : Fin 3, 7684 ≤ seedRef (417+k.val) ∧ seedRef (417+k.val) < 7732 ∧ seedMask (417+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (417+k.val)-7684) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 417 ≤ i) (hi : i < 420) : 7684 ≤ seedRef (i) ∧ seedRef (i) < 7732 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (i)-7684) := by
  have h := origin15Pg417 ⟨i-417,by omega⟩
  rw [show 417+(i-417)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7684 ≤ i) (hi : i < 7732) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15) (i-7684) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  simpa only [show 7684+(i-7684)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt15 (i-7684) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg420 : ∀ k : Fin 4, 7732 ≤ seedRef (420+k.val) ∧ seedRef (420+k.val) < 7785 ∧ seedMask (420+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh16) (seedRef (420+k.val)-7732) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 420 ≤ i) (hi : i < 424) : 7732 ≤ seedRef (i) ∧ seedRef (i) < 7785 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh16) (seedRef (i)-7732) := by
  have h := origin16Pg420 ⟨i-420,by omega⟩
  rw [show 420+(i-420)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7732 ≤ i) (hi : i < 7785) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh16) (i-7732) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  simpa only [show 7732+(i-7732)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt16 (i-7732) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg424 : ∀ k : Fin 7, 7785 ≤ seedRef (424+k.val) ∧ seedRef (424+k.val) < 7838 ∧ seedMask (424+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh17) (seedRef (424+k.val)-7785) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 424 ≤ i) (hi : i < 431) : 7785 ≤ seedRef (i) ∧ seedRef (i) < 7838 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh17) (seedRef (i)-7785) := by
  have h := origin17Pg424 ⟨i-424,by omega⟩
  rw [show 424+(i-424)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7785 ≤ i) (hi : i < 7838) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh17) (i-7785) := by
  simpa only [show 7785+(i-7785)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt17 (i-7785) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7838, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State17) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs412 : i < 412
  · by_cases hs408 : i < 408
    · by_cases hs405 : i < 405
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs406 : i < 406
        · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin2Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin7Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
    · by_cases hs409 : i < 409
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs410 : i < 410
        · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin9Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs417 : i < 417
    · by_cases hs413 : i < 413
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs416 : i < 416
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
    · by_cases hs420 : i < 420
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs424 : i < 424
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
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh18) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State18]
  by_cases h : i<7838
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7838 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7838) hj
    change Sat f (wantedMask (i-7838))
    rw [q]
    exact outGood f good _ hj
