import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x1b94d37036807402200e002800c004, 0xdca69b800c004, 0x6702d80a404e004, 0x6f5c08802400a0030010005, 0x15004a01500680148098010005, 0x342d9bb15004a01500680180098010005, 0xa401c40d006502c0124010005, 0xb401a005, 0x6f5c0a002d014808001c005, 0x2a805b02a8124032005, 0x4a015006801c00a4048005, 0x1680a404a005, 0x1a80a404a005, 0x11404a005, 0x2a812408a005, 0x32812408a005, 0x35e9a9b06a033008a005, 0x11c01e007, 0x3380a404e007, 0x11c04e007, 0x4a015006803380e0052007, 0xa4019c0b60580280124052007, 0x2b812408e007, 0x33812408e007, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0xa404a015006702d81600a004901800a4048008, 0x12c04a00e206501680a404c008, 0x9402a00d003801800a404c008, 0x9402a00f206801a80b4052008, 0x54028c0d005b01c00c005a008, 0x5200d00580248118088008, 0x5200d00570280124088008, 0x5200d00580280124088008, 0x5200e206802c0124088008, 0x5200d0055028012408c008, 0x5200d0058028012408c008, 0x198e0248048014009, 0x16c052009, 0x5200d0065030815c0a0049023808802400a, 0xb600b, 0xa603300b8050026812808800c, 0x1ac8d4d853019806c02e014009400c, 0x53019806502d814009a00c, 0x13405a00d, 0xa703380bc050027812808c00e, 0xa703380dc05e028013c09400e, 0x53819a06e02d813c09a00e, 0x13c05e00f, 0x11e00f, 0xb6013, 0x3a80e406a015, 0x3a81640aa015, 0x12a015, 0x4c02180b6018, 0x4b010007f83e41e40d806082e81700b70530264110018, 0x492018, 0x1c80d4052019, 0x2080e4052019, 0x69bb4260f407602e81640ad055029012408a02d80e4052019, 0x4c8164072019, 0x1a6c01d008803c01c, 0xcdd021803c01c, 0x337998d04f027003c01c, 0x337998d060828403c01c, 0xcde663c03c01c, 0xb601d, 0xb601f, 0x184082021, 0x146023, 0x6f5c0e806c0340194088024, 0x1c80a404e025, 0x3280b4052025, 0x5681b405a025, 0x19408a025, 0x1c80dc052027, 0x19c08e027, 0x2a00b6028, 0xd403a01600a90530290110028, 0x4b2028, 0x960062029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406e029, 0x3c8104072029, 0x1b93cde03841b20c9043016c072029, 0x290067030815c092029, 0x36cc0a303501a4092029, 0x2c4092029, 0x960152029, 0xd0a679c15802c, 0x4ba02c, 0x3881b40ca02d, 0x2b80b602e, 0x6b817c0af055029811c02e, 0xd0a679c15c02e, 0x2d00b6034, 0xda02f01700b50590290128034, 0x1a40d0986d01e80b805902b4128034, 0xda03f41f20b805a82b4146034, 0xd20684c16c036, 0x172039, 0x34dda3f0e004001780ba05c027408003a, 0x34dda3f06002e808003a, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0x1c008003fc1700ad05182800b6040, 0xd3703000b6040, 0x2000ec06082f01700ad0518280118040, 0x4001d80da06082f01740b8056828c118040, 0x7002000c105e02dc140040, 0x960182041, 0x66814409a045, 0x18a045, 0x6b2353614e06701b80b6046, 0x2c815c092047, 0x1bc0ce047, 0x18e047, 0x1a9cd3683200b6048, 0x1a9cd368320184048, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x192049, 0x3940ea06d033819604a, 0xb604b, 0x22107603701b40d0067033411804c, 0x3981c407883901c20cd065032015a04c, 0xd646a6c19804c, 0x1840a204d, 0xa8419a04d, 0xd646a6c19c04e, 0x1840a204f, 0x3591a6d06603200b6051, 0xd7a6b1c1a8054, 0xd7a6b741ac056, 0x1b2059, 0xba05b, 0xbe05b, 0x6e4f37998d0f004001c20d806803340c005b, 0x33760ea07303800c005b, 0xd605b, 0x1b930f804001e20e806783340e005b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6828413205b, 0xcc6838414205b, 0x1b605b, 0x1b9308083c41c205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x6d981d40e607203800d4060, 0x1c908003c81d40e106d03601a00cd05d028c140060, 0x25c12403e4172060, 0x36cc0ea05181a80cc064, 0x1d2069, 0x1de06f, 0xf804001e20ec0740340160070, 0xf804001e20ee0760340160070, 0x542070, 0xa801e2071, 0x1ea075, 0x1b9307c01f80f8078, 0x372610107883040fc07c, 0xde06e4c1f807c, 0x6f041fc07e, 0x146087, 0x3b01a00bc05802b41540a40500238118088, 0x8801a00b00500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x12406601b00b8050026412c088, 0x6a01d00b805802a4146088, 0x7201d00d8068032418c088, 0x8b41b40ba04f027012408a, 0x14608b, 0x8003f41f20ec074036016a0b0056828c13208c, 0xd603b01780b005682a814808c, 0x33415a08d, 0x33c13e08f, 0x77833c18e08f, 0x77833c19608f, 0x146093, 0x5a8274132095, 0x5b827c132097, 0x492098, 0x3500f907882a4146099, 0x6d81f20d705c02dc146099, 0x6c8354192099, 0x7c83641aa099, 0x7c83641ae099, 0x7c83841b2099, 0x5e82d415a09d, 0x7e82f415a09d, 0x5f82dc15e09f, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x8003fc1f20f107603a01b00d005c02dc1600a3, 0x1660a3, 0x6b741760a3, 0x1860a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x4b20a8, 0x3c41620a9, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7e82f416a0ad, 0x7e830417a0ad, 0x7883b419a0ad, 0x7f83c41de0af, 0xf804001e20ee07603a01a00b0, 0x15007c02000f107703a01c20b0, 0xa801e20b1, 0x8841fc0fc07903a81b40ba, 0x8b01fc0fc07903a81b40ba, 0x1c407203501900c5, 0x7c83c41d20c9, 0x3c41a20cd, 0x7e83841ba0cd, 0x7e83c41da0cd, 0x7f83c41de0cf, 0x7c83841b20d5, 0x7c83841b20d7, 0x7c83d41d20d9, 0x8083e41e20e9, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x45a199, 0x4401a9, 0x4521a9, 0x4581a9, 0x4421ad, 0x4521ad, 0x4581ad, 0x4621ad, 0x4581af, 0x4421b5, 0x4501b5, 0x4401b7, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4421cb, 0x4421cd, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x9704b0248, 0xa804b8258, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x3729a6f, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0xdc983e00f005b, 0xdc9e6f331a1e007883a81cc0e406c03340c005b, 0x1bd702d815c0a004d0248118032008, 0x53019805b0280134092005, 0xf1074033014605b, 0xf1074028c0c205b, 0x1500a3038816c07002d, 0x1e20e8064828c0b6058, 0xd483c41d00a3038016c0ae049, 0x15002a0146079034016c032008, 0x22d07883a01880b0056828c0b604c, 0x7883a015a0a905181a00b6058, 0x1e20e805181e40b6058, 0x7883a01500a302d816006a007]
def ts : List Step := [⟨0x3c41d00a8051816c0b0035,66,0x6e806e015202dc06f00aa01b200dc062010e00c800d801c006700a200e4029006500140030000812a012c045008900980192034c04980680156024003480cd0236046404c81180136048404b809c0244034006880d2014e04a406b00910124035c02b804d011c01dc092003d008a01a802180420234047006a809a⟩, ⟨0x4b010007603041700b5056828c14008c,3,0x1b406d8070⟩, ⟨0x12c03e41e20e805b82d41600ad051816c072029,40,0x2100390065811e016a031001b003a00d804b005b80de012c02ac06981110226045403480cd0236046404c806a0230026c0738121012a035004b809c0244034004700d101a4026806b0065⟩, ⟨0xf107402a014605b02c00e4048005,58,0x4f801a000c01ec052010f01b204b4032004b0030044804c00d200d002ac04800ef019e02580128028006401040888113022a01a4066811b0232026408c009b014e04a406b00910124015c047009a00b001dc092003d008a01a802180420234047006a8050009a035c030012b⟩, ⟨0x7883a01500a302d8160072005,42,0x52002200080034023812e00d002ac0488090012403bc0678096004a00a001900410222044c08a8069019a046c08c80990230026c02b804d011c01dc092003d008a01a802180420234047006a809a⟩, ⟨0x3c41d00a8051816c0b0005,46,0x520022021e003402d8019003c04bc03400ab0122024004900ef019e02580128028006401040888113022a01a4066811b0232026408c009b00ae023803b8124007a011403500430084046808e00d50134014002680d7⟩, ⟨0x2a014605b02c0124070007,39,0x12800f809f0026005000e001901a401a005580910120024807780cf012c0094014003200820444089811500d2033408d8119013201a808c009b0086010802b808e0134014002680d7⟩, ⟨0x7883a01500a302d816008a025,48,0x24e0364086010f011e0290042007b00e201e400a809f009401c807780cf0236046404c8121012e027009100d0011c0344069009a01ac035c02c004d00ee049001e80430234047006a8000026001a804b00450230026c0210028⟩, ⟨0x3c41d00a8051816c0b0025,44,0x90016c04f810f002e029000f80220264034807780cf004a00c802081110226045403480cd0236046404c80d700ae01340470077024800f4021811a0238035404d0000026001a804b00450230026c0210028⟩, ⟨0x1e20e8054028c0b6058,60,0x21e029006c807b025a00900320013009600600998131000004c0030012b00a0016002b804d01ae0268089009800d002ac048008e01de033c04b002500ee049001e80450234047006a8028006401040888113022a01a4066811b0232026403501180136010c02100a7025203580488092⟩, ⟨0x25c0d403e41e20e8054828c110060,5,0x9e017c02c405f80d8⟩, ⟨0x1e20e8051816c0b0029,51,0x3b004600880210049407b0135014a0364088012800b2015c06a00930222044c08a8069019a046c08c80990230026c0738121012e027009100d0011c0344069009a00ee049001e804500d4010c021011a02380354053812901ac02440490134⟩, ⟨0xf1074028c0b6058,74,0x8f8016024e01ec00000d9024a00240870088006c02f8072808701d80310075808c0210040c07b00f4009c013c09b00d80268029c094802500ee049004880320050024805580c801920350049803d008a03c806780960234047006a80410222044c08a8069019a046c08c809900d4046004d80430084039c090809701380488068008e01a2034804d00d6⟩, ⟨0xf107402a414605b,70,0x170079006001dc02f80b201be01d80720073010803a4050808f01440384052811000b2013806c008b00fc026006400c9012600f40228043008403c4067811a0238035404e8096012a039c06980970138023804d010801ea042c083811e011204dc09101110226045403480cd0236046404c806a0230026c06b00d401a403440680121⟩, ⟨0x12c07c02000f10740334160070,6,0x6c80de021e028805200e7⟩, ⟨0x1580a805181c40b6059,18,0x1e00be0070048c087005a01b2026008a8069019a046c08c809900d4046004d80d7⟩, ⟨0xf1074028c0b6049,53,0xba00fa02bc0700080016e037809d0083014a04e402c007c00fc025804980e7012a025c04e008e013404240818104020a04180858107023c022409b81220222044c08a8069019a046c08c809900d4046004d80d601a8034806880d00242035c0268138⟩, ⟨0xf107402b414605b,56,0xe602e405080af01c002dc06f00da01e2033c084810b020e04780888113022a01a408c009b00ec02c803c013b007a011403500430084033808d011c01aa024c04e8089026e025804a80d401ce048406980cd0236046404c809701380488068008e01a2034804d00d6⟩, ⟨0x7883a014605b,8,0x148043c09d00d90278035c09c0137⟩, ⟨0x462100078836019c0cd05802b41460a0037016c072029,58,0x3580e400a803a008e807f01cc04200830078023c027003c8085005e00b801880af011601f8047009a01a0033806880d201a6035006b0093007a0114021804201e2033c04b011a0222044c08a8069019a046c08c806a0230026c09e806501ce037805b80840238035404c8102⟩, ⟨0xa3050816c072029,20,0x7401b001b00400128010802180ab01a80444089811500d2033408d8119013201a808c009b⟩, ⟨0x462100078836019c0cd054028c0e005b,81,0xe301ba01ac03380440010000400980180090027c03a802d010a0478084010c0214028c01880a1016c02bc09f00fa0204022c03f009a0228044804c00d00190032806880d201a6035006b009300d002ac0488090011c024807880cf012c0444089811500d2033408d811900d4046004d80e200ca04fc00f005b00a00098050013d009a039c06f00b701b2043c05200d70108047006a8099⟩, ⟨0x100078836019c0cd054028c0e005b,85,0x3f018e031803200e30096037c02f000501f6017400080ad015802b80180011006201cc01700a1010a028c08f010d02120500042008b00fc044804c0116022e034006400c90194034406900d301a80358049803e0086010803400ab0122024004700920238035407880cf012c0444089811500d2033408d8119013201a808c009b01c404fc00f005b00a00098050013d009a039c06f00b701b2043c05200d7⟩, ⟨0x1fa0bd056816c072029,7,0x148030006c01b8037408c009b⟩, ⟨0x8003f41d80d006782c015a0a3046016c072029,36,0xc60180053805200a80198059810001fa02e007c00f9015802d80a1009100d4024804b0118013604500890098016802ec06400ca01ac024c066811b02320264032813f⟩, ⟨0x8003c41b00cd054028c0e005b,49,0x60018a0148059806b017002d808100ae01ee0434086010a014603a805500a9028605040488092012c02d005d80c80194035804980cd0236046404c80e200ca04fc00f005b00a00098050013d009a039c06f00b701b2043c05200d7⟩, ⟨0x6e4c2020f1074816c072029,9,0x5400d8047405400ee0122024808c009b⟩, ⟨0x9741980c8054028c0d005b,45,0x180024012404f8000005400ac090008600ee00a0045007e0134034803400ab0122046004d8090011c024801e804500d4010c02100f0019e025808d811902340098028004d01ae036401600810132047006a805b⟩, ⟨0x1e20d8054028c0e005b,65,0x3f017a02f0058006101e603f008080ff00de036c032006700c000d801c005300a80074093011d01cc05180a200420086045008900980190033006a009300d002ac0488090011c02480888113022a01a4066811b02320264035011801360364032813f028a007802d810f0148014006b80260140013409e80d6⟩, ⟨0x1e20cc054028c0e005b,62,0xc00020020012404f80c1005200a8015803601040498046811d00aa039801601460102022803f009a01a2034806b003e0086010803400ab0122024004700920238035407800cf012c0444089811500d2033408d8119013201a808c009b01b2007802d810f0148014006b8026009a028009e8147⟩, ⟨0x2000ec05682a014608c03c81a00b602d,28,0x258019c0300054003a04500890098019a046c08c809900d002ac048811801360240035008e0124019409f801e00a0035c013004d⟩, ⟨0xf1054028c0e005b,69,0x9f004e0158011807a0110021c04680c30184031001b003b00ee03b407300a7029202dc06f0148028e051400f00d900b6043c0520091006400a0049008e0134046004d8112013002d005d80c80194033006880d201ac033401f00ab007a01140350043008403bc06780960236046404c811a02380354050013d004c014002680d7⟩, ⟨0x3e41d80e906c82b414607102d8124072029,38,0x16001c022004380c3018400d801d8024004403b40448042005001a808c009b022402600558045016802ec06400ca0198035406680ef019e025808d811901320280013007b⟩, ⟨0xdca05200d005702a8140092008,6,0x700010040005808c0023⟩, ⟨0xa805181c40d005b02a812405a005,34,0x2e0046013e00d0026000300420060007000b000e026806900680156024408c009b012001a8047009200a0035c01180ef019e025808d8119013201ec013004d⟩, ⟨0x54028c0e206802d815409202d,31,0x27c00d8017002600000a68023008400a004d004501a401a005580910230026c048006a011c024807780cf012c046c08c809901ae0098026807b⟩, ⟨0x25805181c40b604902380b4052007,16,0x13e006c00b80130134034803400ab0122046004d809000d402380490026⟩, ⟨0x3e415a0a805182640e206802d812408e02d,52,0x1f803f803100c0006600d405300880006011803a000f00b8001804f80640098012c00c000b000e00040a7809a0224026006600d201aa01a005580910120023804900ef019e025803480cd0236046404c806a0230026c032801e00a0035c013004d⟩]
def os : List (Nat × Nat) := [(299,0x3c41d00a8051816c0b0035), (300,0x4b010007603041700b5056828c14008c), (301,0x12c03e41e20e805b82d41600ad051816c072029), (302,0xf107402a014605b02c00e4048005), (303,0x7883a01500a302d8160072005), (304,0x3c41d00a8051816c0b0005), (305,0x2a014605b02c0124070007), (306,0x7883a01500a302d816008a025), (307,0x3c41d00a8051816c0b0025), (308,0x1e20e8054028c0b6058), (309,0x25c0d403e41e20e8054828c110060), (310,0x1e20e8051816c0b0029), (311,0xf1074028c0b6058), (312,0xf107402a414605b), (313,0x12c07c02000f10740334160070), (314,0x1580a805181c40b6059), (315,0xf1074028c0b6049), (316,0xf107402b414605b), (317,0x7883a014605b), (318,0x462100078836019c0cd05802b41460a0037016c072029), (319,0xa3050816c072029), (320,0x462100078836019c0cd054028c0e005b), (321,0x100078836019c0cd054028c0e005b), (322,0x1fa0bd056816c072029), (323,0x8003f41d80d006782c015a0a3046016c072029), (324,0x8003c41b00cd054028c0e005b), (325,0x6e4c2020f1074816c072029), (326,0x9741980c8054028c0d005b), (327,0x1e20d8054028c0e005b), (328,0x1e20cc054028c0e005b), (329,0x2000ec05682a014608c03c81a00b602d), (330,0xf1054028c0e005b), (331,0x3e41d80e906c82b414607102d8124072029), (332,0xdca05200d005702a8140092008), (333,0xa805181c40d005b02a812405a005), (334,0x54028c0e206802d815409202d), (335,0x25805181c40b604902380b4052007), (336,0x3e415a0a805182640e206802d812408e02d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 299 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x24d125c926459222110c88042a20c8f8870e3821b98cd864c30e17a8bc45d82c715a8ad055227a132091446a22b11508a444e225111886442821210808344162090dd86e835c1ad0d606a031a12508e84701c40d906c035418008a04281a80bc05d02400b402e009 else 0x5622a2d504a7a52e296d4b2a54527290d482a2e512a87141c9ea4d3a67d33c98e4c6a4411f68f746a234519a886428210d07a82c3de9ec0f3677839e1cd8e026dd36b1b40d766ba3581ab4d586ab34a19d0cca63d3131820bfc5ed2f39788b7455327d133093e49c) else (if page<3 then 0x805bff9f9af957b53d75eb6f4e796bc51e26f0577ebb59d74eb37533a95d44ea07413851c1ae096fab7b9baadc06cf366daf6d50671b2c5936c85630b17d8b4c59629b14988ec44621b10187ec3c61bb0cd846c2260d30657dcbca5d82dd9690b42581aba15c0acf else (if page<4 then 0xa4651d68e346fa3351868c145fa2ed1528a7451a214f767a13c99de4c7e5ad2ca95fca96531295948ca0245b1c38e045b22cf1668b1c52a28914089fc4f227710988342c215d0ab854c2a214d0a5852428e1450a084fc27a13b09c830c12208d03281840ba04d00d else 0x5e12f0577cbbb5dbeed976bbb0dd7ae8973bb9d5bfedf3551aa8553ea9d54baa3550aa83540a9fd4faa79519a8b543e9ed4f5a7a53ca9bd4dda6e536a9554a4a49524291f48e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 29, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 285) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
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
theorem origin8Pg285 : ∀ k : Fin 2, 5841 ≤ seedRef (285+k.val) ∧ seedRef (285+k.val) < 5899 ∧ seedMask (285+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (285+k.val)-5841) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 285 ≤ i) (hi : i < 287) : 5841 ≤ seedRef (i) ∧ seedRef (i) < 5899 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5841) := by
  have h := origin8Pg285 ⟨i-285,by omega⟩
  rw [show 285+(i-285)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5841 ≤ i) (hi : i < 5899) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5841) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5841+(i-5841)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5841) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg287 : ∀ k : Fin 4, 5945 ≤ seedRef (287+k.val) ∧ seedRef (287+k.val) < 5983 ∧ seedMask (287+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (287+k.val)-5945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 287 ≤ i) (hi : i < 291) : 5945 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5945) := by
  have h := origin10Pg287 ⟨i-287,by omega⟩
  rw [show 287+(i-287)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5945 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-5945) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5945+(i-5945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-5945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg291 : ∀ k : Fin 8, 5983 ≤ seedRef (291+k.val) ∧ seedRef (291+k.val) < 6021 ∧ seedMask (291+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (291+k.val)-5983) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 291 ≤ i) (hi : i < 299) : 5983 ≤ seedRef (i) ∧ seedRef (i) < 6021 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-5983) := by
  have h := origin11Pg291 ⟨i-291,by omega⟩
  rw [show 291+(i-291)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5983 ≤ i) (hi : i < 6021) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11) (i-5983) := by
  simpa only [show 5983+(i-5983)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt11 (i-5983) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6021, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs287 : i < 287
  · by_cases hs285 : i < 285
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs291 : i < 291
    · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin10Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin11Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 38 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 38, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<38) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<38) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12]
  by_cases h : i<6021
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6021 < 38 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6021) hj
    change Sat f (wantedMask (i-6021))
    rw [q]
    exact outGood f good _ hj
