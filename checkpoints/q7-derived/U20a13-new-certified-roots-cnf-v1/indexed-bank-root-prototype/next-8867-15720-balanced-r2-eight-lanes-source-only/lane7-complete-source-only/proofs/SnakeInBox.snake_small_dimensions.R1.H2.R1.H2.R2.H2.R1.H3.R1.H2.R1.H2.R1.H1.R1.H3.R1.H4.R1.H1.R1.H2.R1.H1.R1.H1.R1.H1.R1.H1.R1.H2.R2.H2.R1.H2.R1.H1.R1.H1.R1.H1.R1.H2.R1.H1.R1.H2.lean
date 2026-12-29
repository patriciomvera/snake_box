import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xcbb0248114004, 0x6520114004, 0xe005, 0x4ca14902c011004001900a0030010005, 0xdeb819409202900a0030010005, 0x4440e406a02c014009204400a0030010005, 0x11103281600a004900a0030010005, 0x21103281600a004900a0030010005, 0x37520fe07583981c80e003881a00c205e02d01600a00490100030010005, 0x6f5c0880350148030010005, 0x4d02480d40600290100044010005, 0xb083ac1cc0e403401680b00500248048010005, 0x1b2307581a00b00500278124010005, 0x148044012005, 0x2480a4012005, 0x22810007903b01a00920350100064014005, 0x8801c40a004100c8044018005, 0x3ac0b005002481100700350100064018005, 0x4401a005, 0x1d60e0034015c0a004d0248048022005, 0x4400a00410148080022005, 0x4400e20490148080022005, 0x26005, 0x6402a005, 0xd402a005, 0x11402a005, 0x4600b004902080d4032005, 0xcbb070022010007c830416a0a905002481140500248100040005, 0xcdc04601300790248104040005, 0x1976155093838011008003e41820a004902401140710280124040005, 0x1a80a404a005, 0x11404a005, 0x37ae04d02480d4052005, 0x37ae0cd0268124052005, 0x36fba6e09a04041d60c105c8264052005, 0xcc04001f40e20680268124060005, 0x26812408a005, 0x32812408a005, 0x32813408a005, 0x53019807d0388134092005, 0x37ae07d03c8154092005, 0x32ec0900090040014006, 0x22c05601b007802e006, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x4600b002000c8058028008, 0x8c01e40b00350100064028008, 0x12805401a00ce03701a80a4048008, 0x6b2353614807883441220670248110052008, 0x5200d00500248118088008, 0x5200e20670278124088008, 0x5200ce0580280124088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x35380eb0640248120009, 0x40a06a01d00b805800a, 0x1d600b, 0x8240b803c010006802800c, 0x8540b803c010006802800c, 0x1bd6dd488240b803b010007c02800c, 0x10481840b603c01d808002800c, 0x66e01d6098048021c0b0050024811006000c, 0x4200d, 0x4f807c03600f, 0x4600c204901c0064028011, 0x8403e011, 0x104042011, 0x184042011, 0x1550990042011, 0x2080c4052011, 0x3880c405a011, 0x3880c405e011, 0x388104062011, 0xb0038010007103081700b0011, 0x65d82e014806082c415209204001c40d006702c0140092012, 0xcbb6524124012, 0x32ec013, 0x42015, 0xba015, 0x1c80dc032017, 0x66e0130018, 0x1c80dc06a019, 0x3c80e406a019, 0x308164092019, 0x8500f403e01e00ec06401a, 0x17c0b601b, 0x66e013c01e, 0x49e01e, 0x6c8b58e16007002000c205a02c014004001f, 0xd91e9b81fc0eb03c81c40dc06802f014009a01f, 0x3f817c09e01f, 0x30817c0b601f, 0x3f81840be01f, 0x3645ac70b0038010007102e0168092020, 0x3538110075832013c092048014009e020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb003800fa07903081600a0020, 0xb0038010006102f01700a0020, 0x1b22d6385801c008002f01700a0020, 0x7a021, 0xba021, 0x19b804f0240114021, 0x1b2307c03ac13c021, 0x3820eb06c02e01600a9050026410e028, 0x10007883ac1d00c1054826410e028, 0x15608943f80fd07c83ac1d00c105802a410e028, 0x6798150028, 0x4b2028, 0x3c80e406a029, 0x1a6e0cc03ac12c09104401e4072029, 0xb802000e206e0340134082029, 0x3757b2308083e41d60c10400140082029, 0x1b2307581a4092029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x1a1405702b005c02c, 0x5f02e00fc04001f40e206502e0140078030, 0xb801f40e206e0340184092030, 0xb802000f2071033814009e030, 0x5c010007103701a00a0030, 0x364610107c83ac18208003881a00a0030, 0x608104072031, 0x608204082031, 0x162031, 0x1d80dc06a033, 0x34dc0ba05a02b8158034, 0x4ca034, 0xd916b1c2f80fc04001fc0fa06c02e0158078035, 0x1f407a035, 0x3e81e40ea035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x5e010007903a01a00b0038, 0xd37690417403a, 0x7a03b, 0x3f81f40f603b, 0x1f408203d, 0x17e03f, 0x10007583601820b0054826410e040, 0x290127088438019008083ac1820b805802a013e0940488238110040, 0xe0030417c0bc05c02c0140040, 0x10007883ac1d00c105c02c0140040, 0x15507002000c105c02c0140040, 0x1a6e0e004001d60be05e02e0140040, 0x4e2040, 0x37ae0f80758380150071030014009a041, 0x4081c40c2041, 0x4081f40c2041, 0x18a045, 0x33813c092047, 0x33815c092047, 0x1bc0ce047, 0x1dc0ce047, 0xd4e69b4190048, 0x38814409a049, 0x3c81840b2049, 0x3881a40ca049, 0x3881a40ce049, 0x21407581c40d2049, 0xfe83ac1b80d806683201700a9050026410e04c, 0xeb06e034019a0a0048823811004c, 0xe603b01b80cd065031011804c, 0xd646a6c3980eb06e031011804c, 0x7301d80d0066832818804c, 0x6b203fa0f007583901c00db067032819004c, 0x1fd07583781b80db06a033419004c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0xb801fc0fa07103701a00a004d, 0x1840ba04d, 0x3e81c40da04d, 0x99019a04d, 0xd646a6c19c04e, 0x3881bc0ce04f, 0x3f81c40de04f, 0x5801c008003081780b0050, 0x35380eb06402400c2051, 0x1d60e006703200e2051, 0x1b22d6381680ac054, 0x1840ba055, 0x3f81840be057, 0x1b2059, 0x17c0ba05b, 0x3f81840be05b, 0x1af6d6383581a805b, 0x1b605b, 0x1f40c205d, 0x1ba05d, 0x1be05f, 0x758380126060, 0xd916b1c1c0060, 0x6b241c0060, 0x4081e40e2061, 0x4081f40e2061, 0x4081fc0e2061, 0x4081fc0fa061, 0x1bd70758380182061, 0x21403901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x3f81c40de067, 0x1d2069, 0x1d606b, 0xdd507c02000eb05802a40f0070, 0xdbe6d3c1e0070, 0xdbf6d441e0070, 0x1e2071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0x1f2079, 0x7f02000fd07c83ac16a07c, 0xfe04001fa0fa076037017807c, 0x37ac1fc08003ac1b807c, 0x7f02000fd07d03b01b807c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x55a07c, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b81bc07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x3fe0eb06f03681b00b80500264110087, 0x4c8244112087, 0x548264112087, 0x648264112087, 0x1c106c02e01600a004c8244114087, 0x4f824411e087, 0x7883ac1d00c90580264122087, 0x7c83c41d60c90580264122087, 0x4f826412e087, 0x6601f20d805a8280132087, 0x2000f107583a01b00c105c02a4132087, 0x6401a00a00488238118088, 0x3200d0058024411c088, 0x6601700a004c8258128088, 0x3300c105a826412c088, 0x3300d805c026412c088, 0x1d608b, 0x33412208d, 0x14208d, 0x1a9cca403ac19e0c906082a0132091, 0x688334192091, 0x788344192091, 0x43a0f206d03581a8092, 0x6c8b58e093, 0x2d4132095, 0x1ba095, 0x304142099, 0x6082e4152099, 0x7c83641aa099, 0x7c83641ae099, 0x49e09e, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0xe004001820be05e02e01600a0, 0x1ba0a1, 0x7883041620a9, 0x7c83041720a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x132893c38010006082f01700b0, 0x8083c41820b1, 0x4ca0b4, 0x4ce0b6, 0x7f830417e0b7, 0x7f83dc17e0b7, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x1bd708003ac1c00c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x1d60cb, 0x78834419e0cd, 0x3f41ba0cd, 0x7f837c1b60cf, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x6d436460eb, 0x6df36460eb, 0x369c0eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x410111, 0x418111, 0x422111, 0x42a111, 0x432111, 0x40a117, 0x41a119, 0x420119, 0x42a119, 0x37ae129, 0x37ae135, 0x41a149, 0x422149, 0x37ae149, 0x37ae14d, 0x408161, 0x410161, 0x418161, 0x420161, 0x42a161, 0x430161, 0x428171, 0x37ae171, 0x37ae179, 0x41217d, 0x42817d, 0x37ae17d, 0x448191, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x4581c1, 0x4621c1, 0x4421cd, 0x4521cd, 0x43a1cf, 0x4381f1, 0x4401f1, 0x4481f1, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4601fd, 0x43a1ff, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3645af7, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0x1b230be04041d60c103e81e40e204d01e00e006a005, 0xdebec8f4dc29013809382020f9075830415005c01e00c4048008, 0x1bd70758380182098, 0xeb06783341900a0048822010e04c, 0x1bd707c83ac1c00c906082a012204c, 0x5e01f80eb07002000fe07903a01800a8049, 0x3220f407583041700b504c822010e034, 0x1bd707c03ac1c00c806082a012204c, 0x37afb2307583300fa079038813c09a005, 0xdeb81e40e2068032813406a005, 0x1bd70758380182020, 0x1bd707583801820a9, 0xdebec8c52027012704041d60c1054012406a02900a0044018005, 0x6f5f647ac80e604041d60c90620304150099048021c098005, 0x6f5f647ac80e704041d60c906082a013e099048021c0e2005]
def ts : List Step := [⟨0x1bd7d91eb205201010758304150099048021c042005,65,0x2f00e6020c069008d0230043c0678180019200980bf815502b2055c0aa015002a203cc074009a02fc025400f01160012044003f8057012203b40068044008201080330029021803d4091812401aa00e0095812f0260049c0988128027803fc01f004d025801300b2016500040088035812a025a05a00b5013d⟩, ⟨0x6f5c1d60e006403040e204c,73,0x83005e040c046807f02e603a40b18116003e02dc03e0091026400c8006007900e0046c05980ae02f205d4053810c026204a009e014001c603fc032006502dc0088096813d01cc060408b812202e80390025804c00e20324002000e013400000b2016501ea02fc035817d025405a00b500c1007c01340be01240260049c09180c0018c05a40b3812b⟩, ⟨0x37ae0eb0700320182071,48,0x122058c03780de0130009c018807f013600840120020030404c4094014002820524071811700e20324002000e013400000b2016501ea02fc035817d025405a00b500c1007c01340be01240260049c09180c0018c05a40b3812b⟩, ⟨0x1bd707583801900c1,69,0x17801e20358018007e02ee009001000ea005005e403380d201ba038808c01190234043c067818301920010007009a0218043408a0123024803540978130024e05000a500e3007c01340b7012c004401ac096813d01cc06040be8000018005a40b3812b02f8045c091017401c8012c026016402ca04a80b4016a018202fc06300f5⟩, ⟨0x1bd7075838018204c,43,0x3c80a900fe029c028407800ea01da019c07c80f602ec029c07f802200d604b409e80e6030205f400000c002d2059c095817c022e04880ba00e4009601300b20165025405a00b500c1017e031807a8184⟩, ⟨0x1bab0b804041f20c103881a009e04d,7,0x2c005500e201ba047008d80a9⟩, ⟨0x1bd7d91e9b852026508083ac1820a804f826412c09104702200e204f0268100078005,41,0x5900b4015c071008c00f804740aa814f00ee02bc06e815402a60544064817201e603f40bd806d022001fc0918124029a038c011013d015203480c30072026001ac095016e0292049c06a812d⟩, ⟨0x1bd70758380182071,52,0x1bc05e80b180ad030e024407500ed0124019c0690186015201c806a8130024e04c4094014900c805b8096806b01cc02b807c0184030205f4072000001ea03000b4817c02e8045c091004b009805900b2812a02d002fc0b50167025603040630185⟩, ⟨0xdeb83ac1c00c1,62,0x41008500fc02dc03700f301e805480a700f101d403b406e80cb00ce034808c80eb01d8043c07d00cf031006100730181004401ac0be80e40000012c026016402ca04a80b4016a025804b40b700e3017e0304060017c02e8045c063014a027a0430086811401ea049c06a812f02d2059c0958122⟩, ⟨0x37ac0eb07001f40e20500248064022008,47,0xec01b802a009e025c0238046005a010001a802c013e031c09c8007027e04d409c01460288050c0a2814200c002f006180cc0070034c06a816f025c049c00100120086005c000812901ea014c060016e02e205a40b3812b⟩, ⟨0x197613287002000f907583041780b8058028012409003881600a004901a8080032005,9,0x1390268006800e808f021c03d40988128⟩, ⟨0x197607583041620a904902000e206802c014009202000a0044010005,13,0x4a018e052009f0006026c04d0016007c0198035400b0012⟩, ⟨0x32ec2650e607002000f9075837019a0c105e02e016009204801c40d005802801300920350100064010005,14,0x18034012a028807b818b024a04780090029000400e000b0017⟩, ⟨0x32ec2ac0e607002000f9075837019a0c105e02e016009204801c40d005802801300920350100064010005,14,0x9c8134003400400488163031a04c409400120052000801c0016⟩, ⟨0x1976156073038010007c83ac1b80cd06082f015209204802000e206802c01400980490100064010005,27,0x26003c0035018e052009f0006026c04d000800480122058c03f818e0318033006a81310250004801480020070005800b810a⟩, ⟨0x37ac2ac0e607002000f907583701900c105e02a413009003881a00c204c,61,0x1120108024002880f70080028c09c8095026800f4016007c031a01fc0b180e101220310049818f0218043408a01310250034c06a816f025c049c0720012008600a4001003802c80058059003601f805a40538167002e000409480f500a601400b2812a02d002680b5016c02dc05c4095810a⟩, ⟨0x1b5007581c40d2049,9,0xc8013a0278091812402d605a40b3812b⟩, ⟨0xdeb03e41d60c806082a413009003e01c40c204c,27,0x6400ab015802c2058006d011b032202680b5017001a8037808a812001b8034c06a816f025c049c053816c02dc05c40b3812b⟩, ⟨0xeb04001e40d0058028012406a02000c8030010005,16,0x13200d4063813f004a04ec09d0011001e00b802900f50198035401c0017⟩, ⟨0xeb07003201820a904c02400e204c,50,0x9a813a00200070048816300fe064c06100d1032403780c5005300a004c4094016f025c00480218029000400e00b20165025405a000b0001025203d405900c0006c03f00b48167032202680b5016c02dc04ac0b800d402e2062409380d5⟩, ⟨0x1b2207c83ac1c00d904c82000d005c0280124040008,17,0xb017401800808102016e048c092016d018005a40b3812b002c000409480f5⟩, ⟨0xd916b1c2220e003e81c40a004901e008002800c,10,0x2a805d00c6051c01c81370266030c05e00c0⟩, ⟨0x2000eb06c030415209904381c4062011,3,0x22c024007c⟩, ⟨0x2000eb07003601820a904c82000e205c0280124022008,43,0x41806f805601c2039402d80bb017202f802e8063028e04dc0160197024c04a006980d502de04b80938165025405a00b5016c0024000402180c002d2059c09580ff0200039c072012902dc05c40c480f5⟩, ⟨0x69b855829013809601d60c105f827c0f405c02600f0076035010005001e00c,13,0x54007400fc02b80a8022201f40828083021804c4094008a⟩, ⟨0x15603ac1c00d806082a413207f03e81c40a004c02480d4022008,58,0x31014300b800ec02b0199011002180468166022c01d0048806800d8011c023004800f80054015802c032c020400c010c021a0450098812801a603540b7812e024e04880720165025405a00b5016c0024000409480f5008603fc08000c3017803000b70171031205a40b3812b⟩, ⟨0xf907583801820a904c81f40e20500260124022008,48,0x194032003b00750290052c09b013300580224024009102c601fc0cd00e10264047008d8198032a02f00618123024804c409400d302de04b80b58012000204a407a8043018005b80b48167025606440b800d402e2062409380d5⟩, ⟨0x7c83ac1c00c806082a41320710280130022008,53,0x8024202f805280a601f602e80808102016e02800ae80d90236048008a80dc0336048c092012502500478069816f025c05b407e00e40024000409480f5008603000b480d0032202680b5017001a8049c06a80a702d805b80b8818902ce04ac07f8100⟩, ⟨0x5841d607103401840b00500248044010005,21,0x3c010e00dc00c8047008c00d0016013f026a002c0a181450284048c09200cc007000580090043⟩, ⟨0x7583801900c105482400e204c,62,0xab0161020e0368083011d01c202d802b00b400b0063008a80b50170013805e80dc01620124030819d01840270068819c020003fc0ca00d302de04b80218029000400e00b20165025405a000b0001025203d405900c0006c03f00b48167032202680b5016c02dc04ac0b800d402e2062409380d5⟩, ⟨0x37ac0eb07001c40a00490220064022008,29,0x9102c6004000180de000a00d00c50053002e033009881280024000409480f5008603000b7016902ce04ac0c8817001a805c409380d5⟩, ⟨0x6c8b58e0fc07001fc0fa07103601700ac05002480d4022005,13,0x5500c6017401d01460298020004080180024010c06180c0⟩, ⟨0x7c83ac1c00c105481f40e20500268124022008,47,0x120048802302c602b403f81a001c204c808e011b0330065405600c3026204a0069816f025c010c009819102e0035009380d5002c02ac060016902ce04ac028019f0048000409480f502ca04a80b4016a02d805b80b88189⟩, ⟨0x2000f907583801820a904c82000e205c0280124022008,15,0x6600ca8043018005b80b48167025606440b800d402e2062409380d5⟩, ⟨0x3e41d60e006082a40e20500268124022008,53,0x5016e006c077015602a405840af80d80030044003f81630122024c0d1011b01b803780d080cc026204a006980d502de04b809380fc01c805900090043015603000b48167025603fc028019f0048000409480f502ca04a80b4016a02d805b80b88189⟩, ⟨0x3ac1c00c806082a4120071,40,0xc00674061009c01a2068c055819e032205bc097017001a8049c06a80430052000801c016402ca04a80b40016000204a407a809a0164030001b00fc02d2059c095816a02d805b80b88189⟩, ⟨0x1baa10887301e20eb03401600a004c0248050018008,28,0x23e02b80520096012a032001a8034000e04fc0918124024a04780b5816902e0035009380d5000204a407a80a702d805b80b3812b⟩, ⟨0xdeb08403fc10007583800fa0500248064022008,40,0x226037c07000e1010802f8062804f00be01800168040028a04e8086010d0228049809400d301aa05bc097012702d005a80b600430178005c000812901ea014c060016e02e205a40b3812b⟩, ⟨0x7f839810007883ac1d00e006403041700b004801f4098019,59,0x4e40a2004000c001e803d808e02080178057011f0148025401980c80058001c09f8135034c014c00b81230248049408f016b02e0035009380d50024010c0148002007005900b2812a02d00058000812901ea0268059003601f805a8053816c017803000b70171031205a40b3812b⟩, ⟨0xf907583801900c105482400fa04c,52,0x28e04dc0300014012802dc047006901de03fc02801a7017803900218029000400e00b20165025405a000b0001025203d4059016a02d803000b7016902ce04ac085010b02ae056c0b1015a019a035c0848118019c069006a012701aa04b80b88189⟩, ⟨0x7c83ac1c00c806082a412004c,27,0x48006d80dc0350029c092812801a605bc0b3812b02d805b80af015b019a035c0848118019c069006a012701aa04b80b88189⟩, ⟨0xdeb07f82000eb07001f40a00490220064022008,24,0x19000cc003813f034c014c00b8123024805ac060016902ce04ac0b800d4024e03540090001025205b80b880f5⟩, ⟨0xff04001e20eb07403801820b805481f40b80500248110022008,30,0xa3813700c0005004a00b7011c01a407780ff00a006a800080e4025203d40b2812a02d005a80b60043018005b80b8818902d2059c0958109⟩, ⟨0x3e41d60e00640304152090,64,0x8a0028047007e021001a806c00db01b803780d58024015606a40b1015e02b805680ad80cd0216046008500d70218043408a01250250034c0b780e4008600a4001003802c805940950168002c000409480f5013402c8060003601f805a40b3812b02d405b00b70109019c069006a01710312049c06a812e⟩]
def os : List (Nat × Nat) := [(385,0x1bd7d91eb205201010758304150099048021c042005), (386,0x6f5c1d60e006403040e204c), (387,0x37ae0eb0700320182071), (388,0x1bd707583801900c1), (389,0x1bd7075838018204c), (390,0x1bab0b804041f20c103881a009e04d), (391,0x1bd7d91e9b852026508083ac1820a804f826412c09104702200e204f0268100078005), (392,0x1bd70758380182071), (393,0xdeb83ac1c00c1), (394,0x37ac0eb07001f40e20500248064022008), (395,0x197613287002000f907583041780b8058028012409003881600a004901a8080032005), (396,0x197607583041620a904902000e206802c014009202000a0044010005), (397,0x32ec2650e607002000f9075837019a0c105e02e016009204801c40d005802801300920350100064010005), (398,0x32ec2ac0e607002000f9075837019a0c105e02e016009204801c40d005802801300920350100064010005), (399,0x1976156073038010007c83ac1b80cd06082f015209204802000e206802c01400980490100064010005), (400,0x37ac2ac0e607002000f907583701900c105e02a413009003881a00c204c), (401,0x1b5007581c40d2049), (402,0xdeb03e41d60c806082a413009003e01c40c204c), (403,0xeb04001e40d0058028012406a02000c8030010005), (404,0xeb07003201820a904c02400e204c), (405,0x1b2207c83ac1c00d904c82000d005c0280124040008), (406,0xd916b1c2220e003e81c40a004901e008002800c), (407,0x2000eb06c030415209904381c4062011), (408,0x2000eb07003601820a904c82000e205c0280124022008), (409,0x69b855829013809601d60c105f827c0f405c02600f0076035010005001e00c), (410,0x15603ac1c00d806082a413207f03e81c40a004c02480d4022008), (411,0xf907583801820a904c81f40e20500260124022008), (412,0x7c83ac1c00c806082a41320710280130022008), (413,0x5841d607103401840b00500248044010005), (414,0x7583801900c105482400e204c), (415,0x37ac0eb07001c40a00490220064022008), (416,0x6c8b58e0fc07001fc0fa07103601700ac05002480d4022005), (417,0x7c83ac1c00c105481f40e20500268124022008), (418,0x2000f907583801820a904c82000e205c0280124022008), (419,0x3e41d60e006082a40e20500268124022008), (420,0x3ac1c00c806082a4120071), (421,0x1baa10887301e20eb03401600a004c0248050018008), (422,0xdeb08403fc10007583800fa0500248064022008), (423,0x7f839810007883ac1d00e006403041700b004801f4098019), (424,0xf907583801900c105482400fa04c), (425,0x7c83ac1c00c806082a412004c), (426,0xdeb07f82000eb07001f40a00490220064022008), (427,0xff04001e20eb07403801820b805481f40b80500248110022008), (428,0x3e41d60e00640304152090)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 385 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1838b1454e2961478a2850e27e134095042420f107083441420810187a83b41c50dd05ac2be14a0a4850c28213f097847c234114084840c1f20f807b838c1a60d206803201700b7056826c12a09004702180f807202f81700a2049021810808003901600a4050027 else (if page<2 then 0x3c29de8e8e74439b1c94e367193851c14df66a133f19f0ce466c3341990cac64031f9880c326142c51604af25672aa9550aa054d2a59510a6e4ea27393889bc4b625712b08fc462227911488642b1f00f0c76a38c1c08ddc6d63581aa8d4c6a034b1a50d2468433c else 0x5a72c85618afa577abb95c8ae056c2ac553aa8653fa9d14a6a51527a8f9462a19509a815404a004fe27d93e89f14eca75939e9c64c826353169874bb25c12b09574a5a5212828f147723a91ce8db46aa3511a28be45ea2a10f4859427a1350447e73f29ef0f4e7a1)) else (if page<5 then (if page<4 then 0x7aa3c6de16ef076ebb15d84ea5721b901c34dbd6ddb6c5b50d9f6bbb5d1abed496a434d1a4ad2068fb46da1ecf0670b31998acc465fb26d932c986483239908c7c62ab119872c30617b0b985ac2a610b08181ebf25eaaf0d744ba15cfae39706b775bb2dd56e0b6f else 0x969cb4a55329693d49e64f127093749b64d926b935496a4ad24991dc8e647123791b48d246523191848be45d22090c47fe3451928c5c606249123891448624111f88cc3ee1f50ed861c30a1790a5843c1d20e505b82040ca044fd07de3ebdf56fa47d0bdcdee2f59) else (if page<6 then 0xaa6d532a97530a8b544a9e34dda6ad32698d4b5a59527e8f1473a3951c28db46ba34d19e8cd465a31d17e8af455a1ed07a83b41ba0d50668313fc9fdcfea7953c79e2ceae7553689b3cd9a6cb3649adcd6a67d33c99cccc263b31b981cc0a60330097fcbfa5c92d6 else 0x154e))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5241 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5241 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5241 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5241 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5241 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 50, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5241 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 370) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg370 : ∀ k : Fin 1, 5241 ≤ seedRef (370+k.val) ∧ seedRef (370+k.val) < 5282 ∧ seedMask (370+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (370+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 370 ≤ i) (hi : i < 371) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5241) := by
  have h := origin1Pg370 ⟨i-370,by omega⟩
  rw [show 370+(i-370)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg371 : ∀ k : Fin 4, 5282 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 5325 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (371+k.val)-5282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 375) : 5282 ≤ seedRef (i) ∧ seedRef (i) < 5325 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5282) := by
  have h := origin2Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5282 ≤ i) (hi : i < 5325) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5282+(i-5282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-5282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg375 : ∀ k : Fin 3, 5325 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 5370 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (375+k.val)-5325) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 378) : 5325 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5325) := by
  have h := origin3Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5325 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-5325) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5325+(i-5325)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-5325) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg378 : ∀ k : Fin 2, 5370 ≤ seedRef (378+k.val) ∧ seedRef (378+k.val) < 5415 ∧ seedMask (378+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (378+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 378 ≤ i) (hi : i < 380) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg378 ⟨i-378,by omega⟩
  rw [show 378+(i-378)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-5370) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg380 : ∀ k : Fin 5, 5415 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 5455 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (380+k.val)-5415) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 385) : 5415 ≤ seedRef (i) ∧ seedRef (i) < 5455 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-5415) := by
  have h := origin5Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5415 ≤ i) (hi : i < 5455) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-5415) := by
  simpa only [show 5415+(i-5415)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt5 (i-5415) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5455, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs375 : i < 375
  · by_cases hs370 : i < 370
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs371 : i < 371
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs378 : i < 378
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs380 : i < 380
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 44 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 44, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<44) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<44) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State6]
  by_cases h : i<5455
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5455 < 44 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5455) hj
    change Sat f (wantedMask (i-5455))
    rw [q]
    exact outGood f good _ hj
