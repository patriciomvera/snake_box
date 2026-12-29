import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x1b94d37036807402200e002800c004, 0xdca69b800c004, 0x65023805c014004, 0x6702d80a404e004, 0x5200d004d0248118010005, 0x6f5c0a002d014808001c005, 0xa401c40ca0610280124032005, 0x690342612805b02d00d006701c00c0052005, 0x2a812408a005, 0x5200d006502c0140092005, 0x2900670308154092005, 0x1b80a404e007, 0x2b812408e007, 0x33812408e007, 0x8c02600b0038010006402c008, 0x14609803c81a00b605002480e0040008, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0xa404a015006702d81600a004901800a4048008, 0x9402a00d003801800a404c008, 0xa801500a3038816c070008, 0x5200d00500248118088008, 0x5200e206802c0124088008, 0x5200d0055028012408c008, 0x5200d0058028012408c008, 0x5200d006502c0134092008, 0x198e0248048014009, 0x5200d0065030815c0a0049023808802400a, 0xb600b, 0x11e00f, 0xb6013, 0x1c80d4032015, 0x5580ec05e02b814808c016, 0x12e017, 0x4c02180b6018, 0xcc03601700a004c8250110018, 0xcc03541700a004c8258110018, 0xcc03601700a004c8258110018, 0x492018, 0x104042019, 0x184042019, 0x1c80dc052019, 0x308164092019, 0x3c8164092019, 0x920132019, 0xcdd021803c01c, 0x337998d04f027003c01c, 0x337998d060828403c01c, 0xcde663c03c01c, 0xb601d, 0xb601f, 0x50018004101f00f0070020, 0xb002000c205e02e01600a0020, 0xb003800c205e02e01600a0020, 0x184082021, 0x7082040c2021, 0x146023, 0x3280d4052025, 0x3280d405a025, 0x5681b405a025, 0x19408a025, 0x6f5c0ec06e034019c08c026, 0x1b80bc052027, 0x3380bc052027, 0x3380dc052027, 0x19c08e027, 0x1bc0ce027, 0x1dc0ce027, 0x2a00b6028, 0xd402e01600a90530290110028, 0xd403a01600a90530290110028, 0xf406a01e00e907303901900b00530290110028, 0xcf466ec150028, 0x4b2028, 0x1c80dc06a029, 0xd603b01600ad055029011802c, 0xd0a679c15802c, 0x4ba02c, 0x2080f406a02d, 0xcc05181c40b602d, 0x3881b40ca02d, 0x2b80b602e, 0x6b81dc0af055029811c02e, 0xd0a679c35c0be055029811c02e, 0x68533ce1ae07702f814602e, 0x2080fc06e02f, 0x3881bc0ce02f, 0x13f85c00e206c034014008e030, 0xb803c0100071034019409a030, 0xb803c00e206e03601a00a0030, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0xa800e2031, 0xd20684c4900e006082f4080034, 0x2d00b6034, 0xd20684c16c036, 0x3b819c0ae037, 0x172039, 0x34dda3f0e0040017c0ba05c028008003a, 0x34dda3f06002e808003a, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0x17e03f, 0x1c008003fc1700ad05182800b6040, 0xd3703000b6040, 0x37261c006082f01700a003f01f00f0040, 0x7002000c105f02e0140040, 0x26412e09201c0040, 0x4081c40c2041, 0x4081e40e2041, 0x328154092045, 0x1b40ca045, 0x18a045, 0x33815c092047, 0x1bc0ce047, 0x1c40a2049, 0x3081640aa049, 0x3c81640aa049, 0x3081640ae049, 0x5801c007903881840b6049, 0xd646a6c29c0ce038819c0b6049, 0x3881a40ca049, 0x3881a40ce049, 0x192049, 0x2a013f09904b0248118834019e0cd054828011004c, 0xd646a6c19804c, 0xa802e008003881b80d0050, 0x4420f407903701b40d806b0354188052, 0xb6053, 0xd7a6b1c1a8054, 0xd7a6b741ac056, 0x7082040c2059, 0x4081e40ee059, 0x1b2059, 0xba05b, 0xbe05b, 0x1b930f004001b00d5068028c0c005b, 0x33760ea07303800c005b, 0xd605b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6828413205b, 0xcc6838414205b, 0x37261f808003e41d00d806b835417005b, 0x1b93080838418205b, 0x1b605b, 0x1b9308083e41c205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x6d981d40e607203800d4060, 0x25c12402e4132060, 0xf004001c20de06c0340140060, 0x26412e0920180060, 0xf004001c20dc06b835419e060, 0x4081e40e2061, 0x9601c2061, 0x36cc0ea05181a80cc064, 0x1dc0de067, 0x1b6407503981c806a, 0x1da06d, 0x1de06f, 0x3729b6507903c00e4070, 0x1ee077, 0x1b9307c01f80f8078, 0x1f2079, 0x202081, 0x146087, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0xd403a01700b00548298148088, 0x33415a08d, 0x33c15e08f, 0x5a8274132095, 0x6a8274132095, 0x5b827c132097, 0x6b827c132097, 0x492098, 0x6d81f20d705c02dc146099, 0x6082e4152099, 0x7c82e4152099, 0x7c83641aa099, 0x7083641ae099, 0x7c83641ae099, 0x7c83841b2099, 0x6082f416a09d, 0x7e830417a09d, 0x7e837419a09d, 0x6082fc15e09f, 0x7f830417e09f, 0xf004001c20de06e03601a00a0, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x6b741760a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x4b20a8, 0x6082e416a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x7c83041720a9, 0x4ba0ac, 0x7f830417e0af, 0x4ca0b4, 0x7e830417a0b5, 0x7c83d41aa0b5, 0x7c83dc1ae0b7, 0x8741fc0fc07903a81b40ba, 0x8841fc0fc07903a81b40ba, 0x3fc1de0bf, 0x7e03d010007c83d81e80f007303901b00c8, 0x7a01f00f007483981c80c8, 0x34419e0cd, 0x3841a20cd, 0x7083741aa0cd, 0x3841a20cf, 0x70837c1ae0cf, 0x7c83841b20d5, 0x7e83e41ea0d5, 0x5420f0, 0x37ae119, 0x37ae141, 0x37ae149, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae161, 0x37ae171, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4381a9, 0x4521a9, 0x4421ad, 0x4461ad, 0x43a1af, 0x4521af, 0x4581af, 0x4621af, 0x43a1b7, 0x4461c1, 0x4381e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521e9, 0x4601e9, 0x4581f9, 0x4601f9, 0xa804b8258, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3729a6f, 0x358da9b, 0x35b9ac7, 0x35e9ac9, 0xdc983e00f005b, 0x19c0a302d8140092007, 0x2c0079030816c092041, 0x9741980c8054028c0d005b, 0x54028c0e206802d815409202d, 0x52025006802c01240700290120084010007, 0x492160030816c092019, 0x5182600c205b02c0058028008, 0x5500f206502d8154092019, 0x3c414605b, 0xd7028c13e08e033816c052027, 0xe0051816c092019, 0x3b01600a3033816c092019, 0x14606f033816c092019, 0xcf466ec162049]
def ts : List Step := [⟨0xa3033816c092019,35,0x29002c811e023e03b8063809400b8039803a01200216043403280c60220043c04b8066021c00b40558032006201ec053011b0146032004580c90194032c04c808c⟩, ⟨0x67a33761af07803981c80a60520220092028,9,0x46008e012003e0120020a03f007a80f9⟩, ⟨0x1720a9051826410205b,17,0x6e00d2044805b80b8021c0338053011b0146032004580c90194032c04c808c⟩, ⟨0x19806c03541700a303b016c08c018,32,0x168020c0170020016400840118025006202200190081019a023c07600c701280424085810d00ca0318088010f012e019808700990120008805580cc⟩, ⟨0xa3036019c0b6049,70,0x9812300c2049009100f301f6020804300520160005c00c0051008401cc0510056014a016402d00c301880314047802d00c8023404700e901dc0170073001a0038007801801090216043403280c600cc0438019003100e801ec03c8111019a029808d80a30190022c06480ca0196026404600ea018e0250088010f012e008809080ab⟩, ⟨0xa8051819c0b6049,74,0x5600b001e401440920086007e010c02080820024004406f80af022c00ec08a80d4009a018408400140088033c0478064011a0238074805c01cc01f000d001c003c00c008480740240042c0868065018c0198087002d006400c403d807902220334053011b0146032004580c90194032c04c808c01d4031c04a0110021e025c0480022024202ac0660125⟩, ⟨0x11088743f01e80d703e41b00a304701d80ce05b024811805c029,67,0x20005f80d900fc00b802f800401ba047002000030154039401e807f01b4029406e005200a60144040810a012c031006280cc022203b8073007c00e20054041001701d2031c04a00740034007000f00300212042c0868065018c0440033010e006400c403d80a60236028c064008b019203280658099011803340878097⟩, ⟨0xdeb81d80e2068033811805e029,3,0xf401f8056⟩, ⟨0x6c02e0146076033816c092046,62,0x58012700a204a006f0045015c041c08200fa01ec03d007780f201e0049006180c4011e01f0090002d015601e408880ea02420498041001701d2031c04a00740034007000f00300212042c0868065018c0440033010e006400c403d80a60236028c064008b019203280658099011803340878097⟩, ⟨0xf004001b00d5067828c0c005b,9,0xe20112026804580980190032406500ce⟩, ⟨0x49019907c83d81b00d506783201700a305002040b6059,35,0x350034006c00da021009500db01ac039406c00dd020e040007f010401e803c407900f001280318088010f012e029808d80a30190022c06480ca0196026404600aa⟩, ⟨0x3601700a3033816c092046,69,0x6000be020c05980b4005c02c80118024025602a0042807f0144029c0948082002e0060046808e02140258067008f01d203b8073007c0034007000f00300212042c0868065018c01980870032006201d003d807902220334053011b0146032004580c90194032c04c808c01d4031c04a0110021e025c01300900044048405580cc⟩, ⟨0xcc03601ae0d505c028c0b6018,23,0xb805900b4004600900188032011e0424085810d00ca0318088010f012e019808700990120008805580cc⟩, ⟨0x5b02d0146068033816c052005,29,0x4a000e017803200ab011a023802e00a60146032004580c90194032c04600e60236017c03280c60220043c04b8066021c02640850096⟩, ⟨0x3601aa0b8051819c0b6049,84,0x182036c01700d7017a04b8035006200c602d8036809f01bc04a802280ae020003f807e810401ec03c407780f201e004b4046808e0218042804b00c301880338047810900f80480085810d00ca0318033002d006400c403c811101d40240011012101560330093008300e40334000800d021c02a803f8073025801ec07700c701280440087809701cc01d0053011b0146032004580c90194032c04c808c⟩, ⟨0x1b00b8051819c0b6049,85,0x2e016202d00970023004a02d802280f401fa03d808180ff020202a004e007601c6038800b009a00100028041012f015401fc000808300e60034039012c011a023804c00c30188033804780e901dc039800d001c003c00c008480740240042c0868065018c0198087002d006400c403d807902220334053011b0146032004580c90194032c04c808c01d4031c04a0110021e025c0480022024202ac0660126⟩, ⟨0xd9051819c0b6049,47,0x1e00450112017402ec04180720030021806680ce005a03a407680c70128006800e001e00600424085810d00ca0318088010f012e01980870032006201d003d80a60236028c064008b0192032806580990118008809080ab⟩, ⟨0x51819c0b6049,70,0x5680af009e03ec06a004d01c40148058009b0134014408a0056014a01a4089005b016e02e00918130026204980480022004c048403c807b0130031006280cc019c023c08880cd01d403b407700c7012801700730074014c046c05180c80116032406500cb01180480085810d00ca0318088010f012e01980870099005a02ac0190031⟩, ⟨0xb905182640b6049,55,0x9804d802b009a005808a005000e001a4089005a016e02e009180ce01d203b407700c70128017003a007a014204c804c001400c20398053011b0146032004580c90194032c046001a0038007801801090216043403280c60220043c04b8066021c02640190031⟩, ⟨0xb905181e40b6049,87,0x40c04f007d0106012406b000c02260384070011701a0024c000007e00ae01c001e00630012006400c00160104009c014002b0234003c086010a012c00e0067008f00c802340470111019a03a407580ee018e025002e007400f4028409900980028018407300a60236028c064008b01920328065808c0034007000f00300212042c0868065018c0440087809700cc043804c8032006202d4048811d004404cc05580cc⟩, ⟨0x25d05c828c0b6049,87,0x4002800b003a0040056812201f60150052805500ce016401980e0015e00e8028004e009e035002680c30188023c03200e801dc031c04a005c00e80480016807a014204c804c0091023a033002f00d100be03480850096004e01a406980a802680338046808e0028018407300a60236028c064008b01920328065808c0034007000f00300212042c0868065018c0440087809700cc00c8018810e0132008809980ab⟩, ⟨0x5c828c0b6049,54,0x1a006d0054027409a802701ac01a406880d3015004d001100b502660050030808d0110021c04700ab019c03b4063809401cc006800e001e00600424085810d00ca0318088010f012e01980870032006201d0053011b0146032004580c90194032c04c808c⟩, ⟨0xa3030816c092041,63,0x3e0078804b025a02bc0418082009801dc0150075010c01f802800a40068016002d003600da022004380960186031408880cd01da03b8063809400b8039803a01200216043403280c60220043c04b8066021c00b40558032006201e805081320130029808d80a30190022c06480ca019602640460136⟩, ⟨0x1ac05182000b6049,47,0x2bc025804c00fc0140052005800b4025806180c50222033407700c70128017007300740240042c0868065018c0440087809700cc043801680ab006400c403d00a102640260053011b0146032004580c90194032c04c808c⟩, ⟨0x3e414606102d8164092018,93,0xbe005c036806000d500a200f800800390094011c02e809200d60210055013800be01a805b010701fc03f408200f601ee03d007880ef01e403c00968083010401dc03a80860128030c06200cd019c023c032008d011c0170073007c0034007000f0030024000b403d00a102640260053011b0146032004580c90194032c0460136015200bc03181370218042804b003200620330084810b021a01940630110021e025c033010e0132009801100ab⟩, ⟨0x3e414606102d8124040018,73,0x100018403c4071812d022603840700083010402f0055000000fc006c03780350068002400c8018002c04e40110088010e02ac01c0111019a03a407680c70128006800e001e006001d003d00a102640260053011b0146032004580c90194032c0460136005e018c09b810c02140258019003101980424085810d00ca0318088010f012e01980870099⟩, ⟨0x1f20a3030816c092020,86,0x6e81060208036406c01020202017c02f00c201c800a400f80e301c203800418082001c0464089807e003601bc0248002000000b000c8018002c028004a8006023000a808e813a0070033808880cd01ce03a407680c7012801f000d001c003c00c003a007a014204c804c00a60236028c064008b01920328065808c005e018c09b810c02140258019003101980424085810d00ca0318088010f012e01980870099⟩, ⟨0xf905181840b6049,96,0x22e0128023805d00be024803500b6020e03f807e810401ec03d007880ef01e400dc055012d0172020c02d00820000006c038003c00de002400c0016027200880130028027600bc03181370218042804b00380186031006600cd019c023c032008d011c03a407700c701280170073007c0034007000f0030021201d0090010b021a01940630110021e025c033010e005a02ac019003100f402840990098014c046c05180c80116032406500cb0132023009b00a9⟩]
def os : List (Nat × Nat) := [(289,0xa3033816c092019), (290,0x67a33761af07803981c80a60520220092028), (291,0x1720a9051826410205b), (292,0x19806c03541700a303b016c08c018), (293,0xa3036019c0b6049), (294,0xa8051819c0b6049), (295,0x11088743f01e80d703e41b00a304701d80ce05b024811805c029), (296,0xdeb81d80e2068033811805e029), (297,0x6c02e0146076033816c092046), (298,0xf004001b00d5067828c0c005b), (299,0x49019907c83d81b00d506783201700a305002040b6059), (300,0x3601700a3033816c092046), (301,0xcc03601ae0d505c028c0b6018), (302,0x5b02d0146068033816c052005), (303,0x3601aa0b8051819c0b6049), (304,0x1b00b8051819c0b6049), (305,0xd9051819c0b6049), (306,0x51819c0b6049), (307,0xb905182640b6049), (308,0xb905181e40b6049), (309,0x25d05c828c0b6049), (310,0x5c828c0b6049), (311,0xa3030816c092041), (312,0x1ac05182000b6049), (313,0x3e414606102d8164092018), (314,0x3e414606102d8124040018), (315,0x1f20a3030816c092020), (316,0xf905181840b6049)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 289 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x312188cc426082ff17ecbe45ba2b2954ca6a53428e93e899849f24e126892e49123491a088443821b10a88264112060f8877e3971b00cd864c27a13208d446022b11508a444421f109083441220510187c83761ba0d384c025811c07c82fc114064016806c02e009 else 0x5b5ab81566a7a538a9b94d8a6b531a9894c2a5c520a8bd438a1a503a74938e9bd4d7267131c98d4c5a4411f68f746a234d19a89244320b104e80f3fa9fd0fe47ec3f59f40f867b93d91ec4f367783ba9d28e787363959ab0d2868d33b99d0ce66653209900c7a627) else (if page<3 then 0x828413209303281840be05d0128084035ffcfce7e6be59f2af56796baf1d4aea47413869c10df56fa35fdaf6d736abb4cd9c6cdd66032dd964cab64a32158c2c5f62d31658a8c52627b13188ec44621b10187ec3c619b08d842c1a60cafb97dabe65e52ec1742b98 else (if page<4 then 0xa6cd2368e9467a3351968c545ea2ed14e8a1443a21510688143fa1f505a7fb3e49eecf427793a99aaccca5892bf9504a76527290946c9aa4d11e98e046fe33918a8c445f22b913b88cc45e21d10d88342c215d0ab854c2a214d0a5852428a13d09d84e41de0d3062 else 0x1812c08e043017801bfedfeefc97ccbe45ea2f4174aba4dbe6aa3550aa7552ea83540a9fd4faa79516a84541e9c94e2a6f53769b94db))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 18, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 274) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
  by_cases hh128 : i<128
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := origin0Pg64 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hh192 : i<192
    · have h := origin0Pg128 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg274 : ∀ k : Fin 1, 5841 ≤ seedRef (274+k.val) ∧ seedRef (274+k.val) < 5899 ∧ seedMask (274+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (274+k.val)-5841) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 274 ≤ i) (hi : i < 275) : 5841 ≤ seedRef (i) ∧ seedRef (i) < 5899 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5841) := by
  have h := origin8Pg274 ⟨i-274,by omega⟩
  rw [show 274+(i-274)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5841 ≤ i) (hi : i < 5899) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5841) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5841+(i-5841)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5841) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg275 : ∀ k : Fin 2, 5945 ≤ seedRef (275+k.val) ∧ seedRef (275+k.val) < 5983 ∧ seedMask (275+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (275+k.val)-5945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 275 ≤ i) (hi : i < 277) : 5945 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5945) := by
  have h := origin10Pg275 ⟨i-275,by omega⟩
  rw [show 275+(i-275)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5945 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-5945) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5945+(i-5945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-5945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg277 : ∀ k : Fin 2, 6021 ≤ seedRef (277+k.val) ∧ seedRef (277+k.val) < 6059 ∧ seedMask (277+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (277+k.val)-6021) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 277 ≤ i) (hi : i < 279) : 6021 ≤ seedRef (i) ∧ seedRef (i) < 6059 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-6021) := by
  have h := origin12Pg277 ⟨i-277,by omega⟩
  rw [show 277+(i-277)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6021 ≤ i) (hi : i < 6059) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (i-6021) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6021+(i-6021)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt12 (i-6021) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg279 : ∀ k : Fin 2, 6059 ≤ seedRef (279+k.val) ∧ seedRef (279+k.val) < 6095 ∧ seedMask (279+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (279+k.val)-6059) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 279 ≤ i) (hi : i < 281) : 6059 ≤ seedRef (i) ∧ seedRef (i) < 6095 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (i)-6059) := by
  have h := origin13Pg279 ⟨i-279,by omega⟩
  rw [show 279+(i-279)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6059 ≤ i) (hi : i < 6095) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13) (i-6059) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 6059+(i-6059)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt13 (i-6059) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg281 : ∀ k : Fin 1, 6095 ≤ seedRef (281+k.val) ∧ seedRef (281+k.val) < 6130 ∧ seedMask (281+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (281+k.val)-6095) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 281 ≤ i) (hi : i < 282) : 6095 ≤ seedRef (i) ∧ seedRef (i) < 6130 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (i)-6095) := by
  have h := origin14Pg281 ⟨i-281,by omega⟩
  rw [show 281+(i-281)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6095 ≤ i) (hi : i < 6130) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14) (i-6095) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 6095+(i-6095)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt14 (i-6095) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg282 : ∀ k : Fin 7, 6130 ≤ seedRef (282+k.val) ∧ seedRef (282+k.val) < 6163 ∧ seedMask (282+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (282+k.val)-6130) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 282 ≤ i) (hi : i < 289) : 6130 ≤ seedRef (i) ∧ seedRef (i) < 6163 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (i)-6130) := by
  have h := origin15Pg282 ⟨i-282,by omega⟩
  rw [show 282+(i-282)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6130 ≤ i) (hi : i < 6163) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (i-6130) := by
  simpa only [show 6130+(i-6130)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt15 (i-6130) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6163, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs277 : i < 277
  · by_cases hs274 : i < 274
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs275 : i < 275
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs281 : i < 281
    · by_cases hs279 : i < 279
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
    · by_cases hs282 : i < 282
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
theorem osLen : os.length = 28 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 28, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<28) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<28) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State16]
  by_cases h : i<6163
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6163 < 28 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6163) hj
    change Sat f (wantedMask (i-6163))
    rw [q]
    exact outGood f good _ hj
