import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xcbb0248114004, 0x114012005, 0x26005, 0xdeb81f40e80680328134048005, 0x1a80a404a005, 0x3280d404a005, 0x9402a00d003801800a404c005, 0x32813408a005, 0x37ae07d03c8154092005, 0xd6569bc1c20d104881f40e2005, 0x197604b8228112005, 0x9402a00d003801800a4048008, 0x19760490240024010, 0xcbb0240114010, 0x8403e011, 0x104042011, 0xcbb6524124012, 0x32ec013, 0x6c93592013, 0x9a01d007803801a80c8048014, 0x42015, 0x19e605c82d4050018, 0x8003841b00d005c02c014009904882200c0018, 0x132019, 0xcdd65dc13c01e, 0x66e013c01e, 0x10404201f, 0x18404201f, 0x6eac5540fc05a82000fe05c01e00ec06a01f, 0x608104062021, 0x608104072021, 0x7a021, 0x184082021, 0x7081840b2021, 0xba021, 0x142021, 0x6f5c0e806c0340194088024, 0x5a80e406a025, 0xfc05e027, 0x1dc0ce027, 0x19905f02e81700b705802a414c09604400d806a028, 0xd403a01700b00548298110028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x3880c405a029, 0x3880c405e029, 0x388104062029, 0x3c80e406a029, 0x1b2307581e40d2029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0x3e81b40ca02d, 0xa0030010004101f00f0070030, 0xb801f40e206e0340134082030, 0xb802000f2071033814009e030, 0x5c010007103601a00a0030, 0x162031, 0x1d80dc06a033, 0xfc076033, 0xcf383ac168034, 0x4ca034, 0x3c80e406e035, 0x3c8104072035, 0xd3702e816c0ae05401e4072035, 0xbe03f010007d03881940b8035, 0x3e81e40ea035, 0x5e82e416a035, 0x7a82e416a035, 0xcf383ac16c036, 0xd20684c16c036, 0xd21685416c036, 0x4ce036, 0x3f81e40ee037, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0x172039, 0x3595a4106002e808003a, 0x3f81f40f603b, 0x68501d603b, 0xbe02000fa07a03a01c409a03c, 0xbe03f010007d03a01b00b803c, 0xaa82f810107f838410007d03c81b00b803c, 0xdd585f01f808003d01d00b803c, 0xe004001820b50548280122040, 0x1b230758300126040, 0xe004001820bc05c02c0140040, 0x35959e70758300158040, 0xd3703ac180040, 0xd65690c180040, 0x4e2040, 0x6082e4162041, 0x9c0182041, 0xd6569bc190048, 0x38814409a049, 0x38814409e049, 0x1b2307581e40d2049, 0xd4e83ac1c20d0048821c09c04c, 0x1a9d08003ac1c20d806802440c004c, 0xeb06e034019a0a0048823811004c, 0xe603b01b80d0066832811804c, 0x6a743980eb070834012204c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0x3881b40ca04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0x9c419a04d, 0xab419a04d, 0xd4e87381fe0eb070824410e04e, 0xd656a7419c04e, 0x3881bc0a204f, 0x1a2051, 0xd6481680ac054, 0x3f81e40ee057, 0x5e010007903b01d00d0058, 0x1b2059, 0x3f81f40f605b, 0x1b605b, 0x35920eb06882440e0060, 0x1bab08003ac1c20d806802800f8060, 0x6b242000ff07b03ac1ac0d406802800fc060, 0x2000f107583841b00d0058024410e060, 0x2000e106c03341780a004d0250122060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0x522060, 0xa401c2061, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x1d2069, 0xd9184001d60e106802c00f8070, 0xd9184001d60d0058024810c070, 0x6c8c3e01000758340160070, 0xd9183c01d6070, 0x1e2071, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0xfe03f41f40f4076037017807c, 0x6eac3f810007d03b01b807c, 0x6eac1f807c, 0x55a07c, 0x7e83d41ba07d, 0xab01fa07d, 0x6eac1fc07e, 0x10e8248114086, 0x1108248114086, 0x1128248114086, 0x1168248114086, 0x6520114086, 0x4c8244112087, 0xeb068033c1920b0050024411c087, 0x67824411e087, 0x25c11e087, 0xab055429013809603200d004c825c122087, 0x7c41a00b80580264122087, 0xf107583a01a00c90580264122087, 0x7381d60d00678324122087, 0x27012706601b00a90500264128087, 0x6601b00b80500264128087, 0x66016a0a9050026412c087, 0x5b826412e087, 0x29c12e087, 0x5b82a414e087, 0x39c0eb06f034019e087, 0x3200d0058024411c088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x6601b00b80500264128088, 0x3300c105a826412c088, 0x3300d805c026412c088, 0x58824411a089, 0xf883601a00b004c824812208a, 0x1d608b, 0x8b41b80bc050026812808c, 0x33412208d, 0x6c01e00b105702b0150090, 0x7341a00cd0580280124091, 0x6401a00cd05802a4132091, 0x6082c4152091, 0x7882c4152091, 0x788304162091, 0x70834419a091, 0x7883841a2091, 0x12e093, 0x136093, 0x166093, 0x679c1d6093, 0x6c93592093, 0x6601b00b8050026412c094, 0x4420f407202f01700b505902b0150094, 0x2d4132095, 0x27012702e4152099, 0x5c82dc16a099, 0x6082e416a099, 0x2701270304172099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x6f81fc0c005f82e815c09e, 0x49e09e, 0x6c01e00c005882b81580a8, 0x7a01f00e907303901900a8, 0x4b20a8, 0x7883041620a9, 0x7883a41920a9, 0x684815c0ac, 0x1d60ad, 0x1d60af, 0x7c01e20eb07083401820b0, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x30417a0b5, 0x3f417a0b5, 0x4ce0b6, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x1560aa81fa0bd, 0x4e20c0, 0x8083c41c20c1, 0x8083f41c20c1, 0x7a01f00f007483981c80c8, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x3841ba0cd, 0x7c02000f107703b01d00d0, 0x3f41c20dd, 0x8083f41e20e1, 0x8083fc1e20e1, 0x26408083f41ea0e1, 0x8083fc1fa0e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae14d, 0x37ae171, 0x37ae179, 0x37ae17d, 0x452191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x462199, 0x44a1a9, 0x4521b1, 0x43a1bf, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381cd, 0x4421cd, 0x4481cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4521cf, 0x4401e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x44a1e9, 0x4401f1, 0x4521f1, 0x4601f1, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x15509c04c824e, 0x55a291, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x3591a9d, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x6601700b5054826412c091, 0x34d80eb, 0x6c034019a0b505802a4132091, 0x7f02000fd075838418207c, 0x1e007f83f41c20de06e0340140060, 0x3b01c20dc06683281820a9050024812204c, 0x1ac9d3783ac19c0c803f81e40e206802d014009a005, 0x1ac903c81680b2049, 0xd6483ac1c20df06d83200f2071034014009a005, 0xa603300e206c02e0134092005, 0x1d60dd0678324122087, 0x9c42020b1, 0xeb070834418009204881f40e2040, 0x5e00fa0790340160082035, 0x6c8c1d60e1068030414008003c81c40d00600278124070030, 0xdd587f01d60e105e01e40ea035, 0x36460fc07582000f20740348160070021, 0x1b23cdc83ac1c20b505001e40d2040, 0xd9184041d60e106082000f207103401700b0035, 0xd91e6e41d60c105a82c412208003c81a00b0035, 0x1b23cf383ac1c20b505002000f206802c0100070035, 0x6c8c2020eb07083041000790340170070035, 0xd4e84001d60e106c02440c004c, 0x6c8c1f00eb04f0260100021, 0xd91e9bc1d60e106c030414009103e01e40e2060, 0x1b23d3783ac1c20d104881e40e2005, 0x7e83c01d60e106c034019a0c00500278132092048821c0f8060, 0x6c8c1d608003f81e40e807102680e006a005, 0x3647a6f075838413c09904882000f80790388164082021]
def ts : List Step := [⟨0x1560aa852027012707f41b00d00500264122087,12,0x140034805680a4020004100910121018a0368092809c⟩, ⟨0x1b23d3783ac1c209e04c824410007c03c81c40b2021,45,0xe6005a0124018803f029a05040a7809600d003b40a6007b0136052c0088001024e04a002c014e007c0494070814a0102008803b80d6016604b8067802401c0024c07b80f2012404bc0460013018404b409600f5⟩, ⟨0xd9187f01d60e104f02000f80790388160042005,48,0x4a002003580690102007000d012800b0020c016804900800214018803f004c036801f00760096025807080ec011a03b407180900122035807700ef01e004b807a80fe0262033c070009301ee03c80748092025e021809800f6⟩, ⟨0x3757a6f0f007381fa0eb07083641a00a004c821c0f2071034018009a005,15,0x4e004b00aa026c04e802f807900bc0334065012e01ea03a4096812c⟩, ⟨0x3647a6f12707f41d60e1050026412207c03c81c40c0005,27,0x3840a7814a02a4020407b80f2012602480978086026003d808a0097023e030809680f5016604640918066022404880a5812c⟩, ⟨0x1b23d3783ac1c209e04c824410007c03c81c4042005,32,0xae051407180c800b0036801f0128024a006802d801c0042054c087012402a2035809700f5019e0090070009301ee03c8049012f010c04c007b0150⟩, ⟨0xd91e9bc1d60e104f026412208003e01e40e2021,26,0x7180580122006c09401230032049c04d000100000550061012d0258035805980f001e404b807a812901e803a4049012f⟩, ⟨0x8b43300dc05e02e01620a004c8250126091,5,0xb1015802d005f00bf⟩, ⟨0x6c8c1d60e104f026412208003e01e40e2021,45,0xe60178037405000a7015e027004b815601a4015c02a810e02000410062812402460488090811f01b4032409a80e3024a020402c805b0038006c00d012801e6055405980cf0048038004980f701e403a4049012f⟩, ⟨0x19b804f0240114021,4,0x1e003800d0127⟩, ⟨0x6c8f3ce24e0fe83c01d60e1050026412008003e01e40d0040,37,0x3f008c05180538077014c029405b00c500ae036801f00c901c6049402c005b01ac035c09700f501c0024c07b80f2012404bc0820121021004880870124012e030408f80b3⟩, ⟨0x6c8c3fa0eb070827813208003e01e40e2021,22,0x680190020006c0ac80030000025c08f812901e8033c012008c010c04c007b00c1025005600ab80b3⟩, ⟨0x36460eb070827813208003e01e40e2021,27,0x3400c801000360160071809100260568096812c01e60304094015802ae035805980f001e404b807a812901e803a4049012f⟩, ⟨0xd91e6e449c1c00cc04001e20eb07082f014009904382000f2040,22,0xa3003100ee00ac05280d30286031402b80da007c0324092805800b6035807a00f701e404b807a8128⟩, ⟨0x36460eb070827813209004001f00f2021,33,0xd0032004000d815c0006000004b80c102500560059812901e8033c01200e0012603dc08f810402420438092009101d4022c0ad80f201e003a4049012f⟩, ⟨0xd9183e01d60e104f02000f8021,36,0x250006802c001c004201ec06500d1017402ec0740088017a057408e811b0244048404880ea0116056c074809201ac03b807780f001e203c809700f5025e023c0120149⟩, ⟨0x6c8f53b9e608003c41d60e1058824410007d03c818006a005,24,0x8020c031802800ee01300258007000a00c4019002c017400e807700ef026003d807c80fe026204bc02180bd⟩, ⟨0x1b23cf304001fa0f107583841800b504c824410007d03c8180080035,23,0x37c022812001420470045015f01360044000812c00ac016405980f001e400480938128011802f406e00e9⟩, ⟨0xd91e79849c10007e83c41d60e1050026412208003e81e40c0040,16,0x23a04300450057017603240b000dc007c0368092805b01ee03c804600bd⟩, ⟨0x24e0e004001820b50580280132040,4,0xae032406d805b⟩, ⟨0x6c8c49c10007e03ac1a00b004c824410007903a01c0080021,22,0x258142009a01dc05080b2011201580b1010e023c022805980fe026204bc01200da024a016c07b80f2⟩, ⟨0x6c8f3cc24e08003c41d60e104c824410007d03c8180080021,20,0x2be0004096005600b202ec0b18161017a02300598024024e04a0021803e024a016c07b80f2⟩, ⟨0x3647a6f08003f01d60e1068026412208704001f40f207103000d4060021,24,0xc0017801c00ca00c4018c041806d0084014807700ef025c03d409800f601fa03fc098812f0040008c021812c⟩, ⟨0xdd5e9bc2000eb07083641a00a004c82000fa07903a01a00c0005,20,0xf8025803a80740012023803c805e00ec033406600cb019401dc09700f501fc04c4096812c⟩, ⟨0x1b23cbb09382000f007583841800b104c824410007d03c8180080021,37,0xd0014804200820118022e02000b300e902ca026c096813e00220004096005600b2035806b80b3025e00900090043007c031406d012500b603dc0790086011604c007b003a⟩, ⟨0x1b2307582a00fa07703a01c40d003801a80c0052005,15,0x940420083000400a00060007000a03b8077813001ec03e4098812f⟩, ⟨0x6c8f3cc24e08003ac1c20b104c824410007d03c8180080021,58,0x39807f012800e40290117018801b4082010300ce030c03f00c2018002f805f800102d001dc026004b006200b005c80c901b6059c01d00d6016603b807a812b026603f407f00ff026204bc01200200046049c0940043007c031406d012500b603dc07900860116059009800f6⟩, ⟨0x33cc1980bc02e016a0a004c825812208003c81d00d0035,7,0xc4025802c00ee04c806180c5⟩, ⟨0xd91e79849c10007c03c01d60e106082c014009904882000fa040,52,0x540104018800a01c8012c05580ca00ee029c04f80a8014a002c04c0001017c05a8080011b020e0410086010b0214058806480d701bc02cc07700ef025c03d407f0131025e049c0940043007c031406d012500b603dc0790086011604c007b008f⟩, ⟨0x36479e612704001f00eb070826412208003e8180080021,47,0x48008b00df00fe03a40290044008a01b400b80630138059804d813e00220004096005600b205ac0b480860116059005980f0026003d807f8131025e0090010002300300048093812801b4010c01f012500b603dc079008f⟩, ⟨0x1b23cf309381d60c005c826410007d03c81c4080021,43,0xec0270048025400d0017802e002805a0002804c018e0058063004d01ac035c06f00fa01fc04c40978020002a006006d0043007c049402d80f701e4016809700f50002015809381280166021809800f6⟩, ⟨0x6c8f3cc19908083ac1c20c004f026412208003e81e40e2021,75,0x1a801c003a00e200a405380a90106028c016004700080178018803f004c013809d814d009e01bc0670096012a014c029006d00a2019808a01090220040808180de01dc03bc06a80d601ae04b807a80fc01fa03fc098812f0040008c06d0043007c049402d80f701e404b002c80010138026c0088012024e02cc043013001ec04f802b016d0036006809400cf⟩, ⟨0x36479e608083ac1c20c004f026412208003e81e40e2021,44,0x9c01400238048007e012c03b80a7014a05a80b7016d010c037806a80d601ae04c007b00fe026204bc0120043007c031406d012500b603dc07900cf00b404b807a809b0022015800d801a0024049c09400b3⟩, ⟨0xd20679855829013809381e20eb06802e0140099048821c0f2039,23,0x40008280b8015802e807300a7005800b40238049006200fc06a80d601ae00f806280da024a03dc079009c⟩, ⟨0x6c8f53ba40cf30ab052027012703c41d60e106802e0140099048821c10007f03e81e40d0005,26,0x330110000800180818083014a021403b804c009605c007700ef026003d807f0131025e010c01f00c501b4049407b80f2⟩, ⟨0x3647a9dd20679855829013809381e20eb0708340140099048821c10007f03e81e40d0005,18,0x2500470098031c026817101aa035806b80fe026204bc06d0043007c049407b80f2⟩, ⟨0x1b23cf304041d60e1060027813209104001f40f2021,46,0x5d00a2005801780190061010e05c8027001d012c03e007580ea00f4022c0b7809b025a0044000812c00ac016406f00b3025c03d409780240040008c00901270102007001f00da024a016c00d801a025003dc07900cf⟩, ⟨0x1b23cf303e01d60e104f0244100021,37,0x69005a0124018803f028e0218036808b00a403e007100e302e605b0021803e024a020402d801c0036006809400f701e404c007b008f01fe04c409780cf0040008c0a4815e⟩, ⟨0x1a9d14809c02f80fc07583841820b504c824812208003e81d00e2021,29,0xa0015e02700808104012e044c088810f01a4019409b80bc016a039c034006d00a403e005980f001ca03dc079012e01ea00900100023⟩, ⟨0x1babd3784001d60e106e028013209204882000fa07903a01a00c004c,15,0x25c000010f02cc019405e00b5029001a005980f001ca04b807a812c⟩, ⟨0x3647ac912704001d60dc0608280132092048821810007903881b00c0040,29,0x73010000e403b803a028a05880938117021a004404c809a013602cc07e8131025e004c07a8086026003d801f00da024a016c07b80f2⟩, ⟨0xd91e9bc49c0eb070830413209204882000fa0790388180080021,34,0x8d0106010002940b3000a000005dc036817601c603a40ba8081025c03d407f8131025e0090096812c010c04c007b00c9008600f806280da024a016c07b80f2⟩, ⟨0x6c8f4de0eb070830413c099049024410007d03c81c4080021,43,0x440033010a00da002802b80520002051404a8144003200680930022003802080bc00db0086036801f00c9024a016c05980f701e404b807a812901e803fc098812f019e009001000230258021809800f6⟩, ⟨0x6c8f4de0eb07083401820a004c824812208704001e40e20600260104070030,21,0xca0160017802e0104013e050005b811100c8039c031006600d004b807a812c010c04c007b009c⟩, ⟨0x3647a6f075838418209e04c824812208003e81e40e2021,46,0x400118027a045404e813c01460278065007100bc01c809d803900dc01b401b817a0136002800880010032007c00f005d003600840bc8086016604b809480f4026003d807e00fd026204bc0120023002604b409600f5⟩, ⟨0xd91e79c1d60e1060827813209104001f40f2021,27,0x4fc030803d00b6017806400c9019401dc05080b20112036005d80e2017a022c0bd80b3025c03d407f0131025e033c06080f3⟩, ⟨0x6c8f4de27012703ac1c20b004c824812208704001f40f207703801800b2021,45,0xd200d20350036005e0092020c09c804a010a01e004b005400a403e006c80eb01d402c803e80b301dc03bc07800f1025c03d409800f601fe04c4097802000460204021803e024a03dc079008b00f404b40960077⟩, ⟨0x1b23cf3e6e449c0eb070830013209104382000fa07903801a0042005,47,0xd401280330106000801e00270050003000a0007000a00ac01b00ba007405f4026004b01dc03bc07a013001ec03e407d00fb01fc04c40978020002a030407980210080016006b012e01ea010c01f012501c203dc079008b⟩, ⟨0xd91e79f37224e0758384180099048821c10007d03c81c0042005,19,0x2e8051002b00bc00c8030808702fc01e804580f4025a04b0079802100b0035809700f5⟩, ⟨0xd91ea743320eb070834012208704001f40f207102080d4060005,20,0xe001c804b0039029a00dc036806602280440081010301fa04c409780400086021809800f6⟩, ⟨0x6c8f53b9b913809381d60e1068028013209104382000fa0790388104060005,22,0xb4002b0148060007a00c501b4013003b804b010c04c007b004001fc04c40978043007c049407b80f2⟩, ⟨0xd9183e01d60e104f0244100021,61,0x9600a605340368068002e04d0063002b006000e80c0807700960028043017f0138026c00880010086010000c801a01b400f800d8021024a0160070817c002604b409600f3018205d006b00b301ee03c809700f5025203d009800f6011e03f807f8131025e033c0120020004600600a4815e⟩, ⟨0x66e813c0920480104042012,4,0x1a0064008001b⟩, ⟨0x36460eb07083041780b8058026412808804001e40e806802000e006a021,12,0x208042c057005700ee051c02580fe026204bc0120023⟩]
def os : List (Nat × Nat) := [(335,0x1560aa852027012707f41b00d00500264122087), (336,0x1b23d3783ac1c209e04c824410007c03c81c40b2021), (337,0xd9187f01d60e104f02000f80790388160042005), (338,0x3757a6f0f007381fa0eb07083641a00a004c821c0f2071034018009a005), (339,0x3647a6f12707f41d60e1050026412207c03c81c40c0005), (340,0x1b23d3783ac1c209e04c824410007c03c81c4042005), (341,0xd91e9bc1d60e104f026412208003e01e40e2021), (342,0x8b43300dc05e02e01620a004c8250126091), (343,0x6c8c1d60e104f026412208003e01e40e2021), (344,0x19b804f0240114021), (345,0x6c8f3ce24e0fe83c01d60e1050026412008003e01e40d0040), (346,0x6c8c3fa0eb070827813208003e01e40e2021), (347,0x36460eb070827813208003e01e40e2021), (348,0xd91e6e449c1c00cc04001e20eb07082f014009904382000f2040), (349,0x36460eb070827813209004001f00f2021), (350,0xd9183e01d60e104f02000f8021), (351,0x6c8f53b9e608003c41d60e1058824410007d03c818006a005), (352,0x1b23cf304001fa0f107583841800b504c824410007d03c8180080035), (353,0xd91e79849c10007e83c41d60e1050026412208003e81e40c0040), (354,0x24e0e004001820b50580280132040), (355,0x6c8c49c10007e03ac1a00b004c824410007903a01c0080021), (356,0x6c8f3cc24e08003c41d60e104c824410007d03c8180080021), (357,0x3647a6f08003f01d60e1068026412208704001f40f207103000d4060021), (358,0xdd5e9bc2000eb07083641a00a004c82000fa07903a01a00c0005), (359,0x1b23cbb09382000f007583841800b104c824410007d03c8180080021), (360,0x1b2307582a00fa07703a01c40d003801a80c0052005), (361,0x6c8f3cc24e08003ac1c20b104c824410007d03c8180080021), (362,0x33cc1980bc02e016a0a004c825812208003c81d00d0035), (363,0xd91e79849c10007c03c01d60e106082c014009904882000fa040), (364,0x36479e612704001f00eb070826412208003e8180080021), (365,0x1b23cf309381d60c005c826410007d03c81c4080021), (366,0x6c8f3cc19908083ac1c20c004f026412208003e81e40e2021), (367,0x36479e608083ac1c20c004f026412208003e81e40e2021), (368,0xd20679855829013809381e20eb06802e0140099048821c0f2039), (369,0x6c8f53ba40cf30ab052027012703c41d60e106802e0140099048821c10007f03e81e40d0005), (370,0x3647a9dd20679855829013809381e20eb0708340140099048821c10007f03e81e40d0005), (371,0x1b23cf304041d60e1060027813209104001f40f2021), (372,0x1b23cf303e01d60e104f0244100021), (373,0x1a9d14809c02f80fc07583841820b504c824812208003e81d00e2021), (374,0x1babd3784001d60e106e028013209204882000fa07903a01a00c004c), (375,0x3647ac912704001d60dc0608280132092048821810007903881b00c0040), (376,0xd91e9bc49c0eb070830413209204882000fa0790388180080021), (377,0x6c8f4de0eb070830413c099049024410007d03c81c4080021), (378,0x6c8f4de0eb07083401820a004c824812208704001e40e20600260104070030), (379,0x3647a6f075838418209e04c824812208003e81e40e2021), (380,0xd91e79c1d60e1060827813209104001f40f2021), (381,0x6c8f4de27012703ac1c20b004c824812208704001f40f207703801800b2021), (382,0x1b23cf3e6e449c0eb070830013209104382000fa07903801a0042005), (383,0xd91e79f37224e0758384180099048821c10007d03c81c0042005), (384,0xd91ea743320eb070834012208704001f40f207102080d4060005), (385,0x6c8f53b9b913809381d60e1068028013209104382000fa0790388104060005), (386,0xd9183e01d60e104f0244100021), (387,0x66e813c0920480104042012), (388,0x36460eb07083041780b8058026412808804001e40e806802000e006a021)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 335 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2f19784bb25b82d696a8b0657e2bc95d0a8a51f28b93f89c04da269934499c4cd265930c93248e240118088c43d21c90e085a42a214109475e3a61d20e787383521928c605802a714e0a6c520266131897c49a150066032c1880c1052828c13c09b03c0168050027 else (if page<2 then 0x48623ed1e48ea473237d1668ad44e221d108855427a09904281d40d205cffe7fe3fe9fb0fd47e73f31f78fac7cc3e21ed4f3e7873c29e00e747303871c2ce0c70337d9bd8dea6b13571ab0d4669c34a1a04cfe6663311920c6663031798b0c2a6143031808bdc5e8 else 0x602b00d7e2bed5f2af797babce5e4aef16ecb605aa2cf961cafe57e2bcd5e4af15752b855a4ac455faae9572ab755aaac155eaa9550aa81538a8d53a29c94e0a6f5372935470a2f512a88d43ca124f227813b69be4daa6d135e9ad4b9a5b92cc9534a124e123a90d)) else (if page<4 then 0x817408201afd47d9be65f0cf4a7a33cade50f257923c85e3ef1e7883c21df6ef877b3bd5dc8e9f7453a09cf4e5670c3859c2ae026fbb7b1b7cdb06d7b6a5b04d7d6bbb589a92d41696b495a40d1c659b2b190cc8464131f98f0c7363931c584ec1760a304581ac07 else (if page<5 then 0xa2d508a83d414a034fde7ed3f39e3cdae6952b594547822d71678b2457a2b11568aa45422931478a2c4da23910d886442e21510988443be1db0eb86d435e1ad0d586a434e17b0ba85cc2de16d0b585a426e13509984c425e12107583741660af05682ac15209b04b else 0x51f28f747aa3bd1da8eb470a37d1ae8d5467a32518e8bf45c))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4460 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4460 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4460 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4460 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 50, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4460 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 306) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4460 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4460) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg306 : ∀ k : Fin 1, 4528 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 4603 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (306+k.val)-4528) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 307) : 4528 ≤ seedRef (i) ∧ seedRef (i) < 4603 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4528) := by
  have h := origin2Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4528 ≤ i) (hi : i < 4603) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4528) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4528+(i-4528)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4528) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg307 : ∀ k : Fin 2, 4736 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 4799 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (307+k.val)-4736) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 4736 ≤ seedRef (i) ∧ seedRef (i) < 4799 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4736) := by
  have h := origin5Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4736 ≤ i) (hi : i < 4799) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4736) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4736+(i-4736)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4736) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg309 : ∀ k : Fin 1, 4854 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 4957 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (309+k.val)-4854) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 310) : 4854 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-4854) := by
  have h := origin7Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4854 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-4854) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 4854+(i-4854)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-4854) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg310 : ∀ k : Fin 2, 4957 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 5088 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (310+k.val)-4957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 312) : 4957 ≤ seedRef (i) ∧ seedRef (i) < 5088 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-4957) := by
  have h := origin8Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4957 ≤ i) (hi : i < 5088) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-4957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 4957+(i-4957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-4957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg312 : ∀ k : Fin 7, 5088 ≤ seedRef (312+k.val) ∧ seedRef (312+k.val) < 5166 ∧ seedMask (312+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (312+k.val)-5088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 312 ≤ i) (hi : i < 319) : 5088 ≤ seedRef (i) ∧ seedRef (i) < 5166 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5088) := by
  have h := origin9Pg312 ⟨i-312,by omega⟩
  rw [show 312+(i-312)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5088 ≤ i) (hi : i < 5166) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5088+(i-5088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg319 : ∀ k : Fin 16, 5166 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 5245 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (319+k.val)-5166) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 335) : 5166 ≤ seedRef (i) ∧ seedRef (i) < 5245 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5166) := by
  have h := origin10Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5166 ≤ i) (hi : i < 5245) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-5166) := by
  simpa only [show 5166+(i-5166)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-5166) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5245, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs309 : i < 309
  · by_cases hs306 : i < 306
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs307 : i < 307
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs312 : i < 312
    · by_cases hs310 : i < 310
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs319 : i < 319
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11]
  by_cases h : i<5245
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5245 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5245) hj
    change Sat f (wantedMask (i-5245))
    rw [q]
    exact outGood f good _ hj
