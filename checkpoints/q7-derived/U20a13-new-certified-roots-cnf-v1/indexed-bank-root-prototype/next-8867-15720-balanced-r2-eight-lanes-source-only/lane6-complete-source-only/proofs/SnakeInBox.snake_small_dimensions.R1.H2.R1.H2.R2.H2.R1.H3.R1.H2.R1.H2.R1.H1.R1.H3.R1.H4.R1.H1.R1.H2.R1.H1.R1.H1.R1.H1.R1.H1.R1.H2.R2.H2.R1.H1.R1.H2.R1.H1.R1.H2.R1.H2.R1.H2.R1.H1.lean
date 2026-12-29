import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xcbb0248114004, 0x6f5c08802400a0030010005, 0x36460eb05400d406002900c8030010005, 0x36460eb05400e006a0300148030010005, 0x1b2307581a00b00500278124010005, 0xc8044012005, 0x148064012005, 0x114012005, 0x8801c40a004100c8044018005, 0x4401a005, 0x13401a005, 0xd91e9b85581c008003e01d60bc05002440e20570100064028005, 0x6402a005, 0xd402a005, 0x5300fa071028013402a005, 0x9402a00d003501800a4032005, 0x34dc2ac09403ac1620910340100032005, 0xcf309382300a804c0160040005, 0x1a80a404a005, 0x3280a404a005, 0x11404a005, 0x9402a00d003801800a404c005, 0x36a5b230b804a01e00eb05402000ce05001c00c0052005, 0x66e023009802c0104052005, 0x34dc1fc09a04001e00eb07002f01020780388104052005, 0x3647a6e09a03f41ea0eb03c0104052005, 0x36fba6e13804d01d60c105c8264052005, 0x36460eb06601f40e20500268104060005, 0x2a813408a005, 0x32813408a005, 0xa603300e206502e014009a005, 0x1d60e006601c40d806002e015809e005, 0x4400a00300100044018008, 0x4600f202000c8058028008, 0xcdc04601300380100058028008, 0x27008c01600ae0290100064028008, 0x36fa0f807901c80b00350100064028008, 0x9402a00d00380148098048008, 0x9402a00d003801800a4048008, 0x12805401a00ce03701a80a4048008, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0xdeb81f40b603c010007c02800c, 0xa603300d805c028013408800c, 0x5380dc05e027813408c00e, 0x4f807c02e00f, 0x93c02e00f, 0x11e00f, 0xcbb0240114010, 0x3880c405a011, 0x3880c405e011, 0x388144092011, 0x38814409a011, 0x1640ae017, 0x66e0130018, 0x8403e019, 0x104042019, 0x1c80d4052019, 0x2080e4052019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0xec06601b, 0x16c07601b, 0x1ec07601b, 0xcf037814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x608104062021, 0x608204082021, 0xba021, 0x19b804c0240114021, 0xeb0700278130021, 0x1b2307c03ac13c021, 0x9b02d80ec03e01c00dc064026, 0x6f5c0ec06e034019c08c026, 0x6f5c0dc06803381640ae026, 0x3380bc052027, 0x1c80c4052027, 0x5480c4052027, 0x3380dc052027, 0x19c08e027, 0x1a40ce027, 0xe806c02dc1600a904c822010e028, 0xab044a0eb06c02e01600a9050026410e028, 0x22507583a01820b0054826410e028, 0xd403a01700b0054829010e028, 0x13286a01d00b00548298110028, 0x6798150028, 0x4b2028, 0x388104062029, 0x3c80e406a029, 0x3c8104072029, 0xb801e40e206e0340134082029, 0xb802000e206e0340134082029, 0x36a5b2307581c40d2029, 0x1a1405702b005c02c, 0x3881b409a02d, 0x1b2307c03c01d60e00360140082030, 0xb802000f2071033814009e030, 0x5c00e206e03601a00a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x608104072031, 0x60810407e031, 0x1a1407581c4082031, 0x162031, 0xda03e41aa0bc05c02d4148034, 0x34dc0ba05a02b8158034, 0x4ca034, 0x10407a035, 0x5e00fa0790340160082035, 0x3c81d40aa035, 0x7a82d414a035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3c81dc0ce037, 0x5e010007903b01d00d0038, 0x172039, 0xd37690417403a, 0xbe03f010007d03d01c409a03c, 0x1f408203d, 0x15509380fa03d, 0x2aa0800304152099048823010e040, 0x2000c105e02d41600a004c8258110040, 0x2aa12704001820b004c8258110040, 0xe004001820b50548280122040, 0x15507002000c105c02c0140040, 0x1a6e0e004001d60be05e02e0140040, 0x4e2040, 0x4081f40e2041, 0x4081fc0e2041, 0x1d60c10588244102041, 0x1f00f00758380102041, 0x18a045, 0x5380dc05e028013c094046, 0x33815c09e047, 0x1b2307581c40d2049, 0x2d813c09a04b, 0x3980eb068033413604c, 0x3980eb068033414204c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x38814409e04d, 0xeb068817409e04d, 0xb801fc0fa07103701a00a004d, 0x1740aa04d, 0x1740b604d, 0x1f40ba04d, 0x3881b40ca04d, 0x3e81c40da04d, 0x93c19a04d, 0xab419a04d, 0xd646a6c19c04e, 0x3f817c0b604f, 0x3881bc0ce04f, 0x5c010007103701b00d0050, 0x1d60e003001680ac054, 0x1ae057, 0x1b2059, 0x1be05f, 0x758380126060, 0x1ac707e83741ac060, 0xd916b1c1c0060, 0x6b241c0060, 0x36a5b2307303900cc064, 0x1dc0d2067, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x1d2069, 0x6c8c2000eb06c03401600a004c824410e070, 0xdbf6c8c1e0070, 0x4081f40f2071, 0x1e2071, 0x1d6073, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0x1f2079, 0x7f02000fd07c83ac16a07c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x55a07c, 0xab01fa07d, 0x6eac2000eb06f03041780b805b82c014007e, 0xdd587f82000f907582f816e07e, 0xff04001fe0fa07b03b817c07e, 0x6eac1fc07e, 0xab0520266132096049c07e, 0x6520114086, 0x9601d00d805c02c01520a004c823c110087, 0x1560aa84400d805c02c01520a004c8244110087, 0x648244112087, 0x6482a4112087, 0x1c106c02e01600a004c8244114087, 0x4f824411e087, 0x25c11e087, 0x6601b00b8050026411e087, 0x31c11e087, 0xab055429013809603200d004c825c122087, 0x7883ac1d00c90580264122087, 0x13806601f20c90608264122087, 0x3ac19e0c90580280122087, 0x7381d60d00678324122087, 0x4f826412e087, 0x6b826412e087, 0x6b827c12e087, 0x29c12e087, 0x5b82a414e087, 0x7201f20d70680324152087, 0x67832418e087, 0x6401600a00488238118088, 0x7883ac1920b0054824411c088, 0x3200d0058024411c088, 0x6601700a004c8258128088, 0x6601b00b80500264128088, 0x3300c105a826412c088, 0x7201b00d00648318188088, 0x1c80e203a01c80d0066032418c088, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0x68824411e08d, 0x12a08d, 0x13608d, 0x1ba08d, 0x7381dc0d0067832818c08e, 0x6601700a904c8258128091, 0x304142091, 0x6082c4152091, 0x788304162091, 0x68833c192091, 0x788344192091, 0x2d4132095, 0x6082e4152099, 0x7c8304172099, 0x6c835c192099, 0x7c8364192099, 0xfa077036c1a00cf066831813e09a, 0x49e09e, 0x1c008003041780b805b82c014009f, 0x7f830417e09f, 0x6f835c19e09f, 0xe004001820be05e02e01600a0, 0xd203ac1500a5, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x6082e416a0a9, 0x6082e416e0a9, 0x7c83041720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x4ca0b4, 0x6082e416e0b5, 0x7c83041720b5, 0x30417a0b5, 0x3ec0fe07b83981ac0b6, 0x7f830417e0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x8083f41f20c1, 0x6a83341920c5, 0x1c407203501980c5, 0x68833c19a0c9, 0x7483641a20c9, 0x7c83a41b20c9, 0x7c83c41d20c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae137, 0x37ae14d, 0x37ae14f, 0x37ae171, 0x37ae179, 0x37ae17d, 0x452191, 0x45a191, 0x462191, 0x440199, 0x44a199, 0x45a199, 0x43a19f, 0x46219f, 0x4421a5, 0x44a1a9, 0x4421b5, 0x4381c1, 0x4401c1, 0x4481c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x44a1c9, 0x4421cd, 0x4401cf, 0x4481cf, 0x4601cf, 0x44a1e9, 0x4401f1, 0x4481f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4601fd, 0x43a1ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x358e0e006d03581a8060, 0x4600b00380100064010005, 0x10007c83c41d60d00648304132087, 0x6f5c0880350148030010005, 0x3ac1820b10488104072020, 0x3539948075834019e0c906082a0132091, 0x1bd70758380182061, 0x10007583601820b0054826410e040, 0x37561fc08003ac0ba04d, 0x1a6e13804601d60d0067831815209e04c02381100870128080028008, 0x6f5c0fa05b01d808002800c, 0x3ac1c006002d0164092019, 0x6f5c4e00eb07001f40d0060028013809203b0100064018008, 0x37ae1000758380182090, 0xdd584001d60d806082a4132091047021c0f8028, 0x36fba6e09a04001d60d8060826412208703880c4052005, 0x66e02000eb0700304152098048823010e021, 0xdd5e6e02000eb0700304152098048821c0f8021, 0x37ae10007583801900c1, 0xd9183ac0fa071028013c082029, 0x1bd7d9183ac0fa071034014009e04d01a80c0048005, 0x37ae100075838019a0c1, 0x1bab08003ac1b80c105482440f8040, 0x37ae10007583801820a90388100040019, 0xdeb83ac1c00cc06082600fa07102e013c082020, 0xdeb84001d60e006082a413008c0388170050020, 0x6c8f4dc2250fb067823010007e83e41d60c905c02c01520a004d023811008702080a0032014, 0xdeb83e01d60e006082fc0e206e03401700ac050020808003200c]
def ts : List Step := [⟨0xdeb8ab044a1f60e006782000fd07583801820b8054826811c07102e00a0040019,45,0xaa02ec002c059817501ec0490061800a001805c804e80a7003c04a00000091012005c008c01210236045c05281580136033407400e702d0030006f015302a804740ab81590146037c0b68156023c02980b0810b⟩, ⟨0x6f5c2000eb07003441820a904c01c4050020,84,0x7e027c03c807102aa00a003b806a00de01d803380aa00da01d00058087016603e807d80fc00f005dc09e01490266053c0a6814b016c038407200e302e804a809580ff0200042808c811c001402bc006009d014e0078094000001220460090811b022e02e408580b802e602480480172006c026c06680e801ce05a006000de02a6055008e815702b2028c06f816d014c05c00ad00a502c205600ab011e⟩, ⟨0x37ae10007583801a20c105482600e2020,58,0xa50108029a03f007f00190030021c050805e00be005c0300178021602e00b9809d014e00780490124024c04a009501170230048408d815a014a056000000af0122026c06680e801ce05a006000de02a6028c06f816d012005c00ab011e02e400d80aa011d02ae05640530161⟩, ⟨0x6f5c1d60e0066030413007d038813c082020,7,0x5cc04b0090014c05840ab011e⟩, ⟨0x6f5c2000eb07003041520980388170050020,67,0x1a80aa806700f2021c01480fe0156010c06e80c601920360096813f027c05380a680b6013a03900538174003c04a0095010a022e046008c811c0242046c0ad00a502b0030c00500af01220240006000002f205e80b900360136033407400e702d0030006f015302a804740ab81590146037c0b68156023c02980b08170⟩, ⟨0x2ac08003ac1c00d006603241780b005482801220710300174040019,36,0x1ba03f8064800b01b004f0096813f027c053c0a7014d013e058c04a0095022e056805281580186030006f009002ac0478006000002a6055008e815702b2029806f80a3⟩, ⟨0x1bd708003ac1c00c105482600e2020,61,0x14a0210053407e00fe00320060043805e0142019c04e801700b60180053817b003c05f008580b8017205e80bc8172006c049009301280254045c08c0121023605680528158000002bc048809b019a03a00738168018003780a98154023a055c0ac80a301be05b40480170014c05840ab011e⟩, ⟨0x1b230b803ac0fa07903881b80d8050,5,0x9e015c02a8090811b⟩, ⟨0x6f5f647a6e08003ac1980c906082c0152099044021c0fa0710278134040005,40,0x7c01e4025815500e8014c054006a00d201a002a009e0050006c0b7008400f6058807f00f0016605f804e80a7003c003804b0098024e04a009500ff0200042808b81180242046c0050091⟩, ⟨0x37561000758304152099048821c0f8040,5,0xe402e201f4091011c⟩, ⟨0xdd584001f20eb0648304152099048821c0f8028,9,0xc102d203f807800e7018603a0076805a⟩, ⟨0xdd5e9b83f817808003ac1920c105c02c013209104382000f8079034019c0c0038,25,0x10700e802f807b00760152031403b80ef0162029005b80b601fe040008500df023204700ac0156023c039c08580b8⟩, ⟨0xab03fa0eb0648304152099049024410e028,17,0xe6018e038806c00e0022204b402b00550262053c0a7014d01ce030c07400ed⟩, ⟨0x37ae10007583801820a904c81f00e2028,48,0xd0060803200a7003c058c0c180aa010e02cc0c08128025404ac08b81180242046c00000af0122026c06680e801ce05b4048017001da02e40c00168018003780a98154023a055c0ac80a60146037c0ad00a502c205600ab011e⟩, ⟨0x3647a6e09a04001f20eb06482e01600a9050026412208703e0104052005,12,0x29802dc061001901e002d0091011c018602e405c015a⟩, ⟨0xdeb84001d60e006082a40e2020,47,0x29c04b806400c6021c059818500b606100c0017f01da05f4048809b019a03a0093012a022e0460090811b02b402940ac000001ce030c0b680c001bc054c0aa011d02ae056405180df02d002400b800a602c2055808f00af⟩, ⟨0x34dc12807803ac19e0cc064830415009104381a0032005,32,0x21e01b006e0104022403e008280dd01ee01b40a2013f027a04dc09a800f0284050403580ce01aa033407500ff0200042808b811801ce030c02c811d⟩, ⟨0x6f5c1d60e0066030413007d038813c052020,41,0x4f004401940268035013a008c0538083003c007c0bd009601300490094012a022e04600300121023602940ac000c000c00d8000015302a804740ab815901be028c0488090014c05840ab011e⟩, ⟨0x1bd708003ac1c00c104c01c4080020,75,0x2ec081809c014401d00448052004e027404600a7013e00d400e801c004a00880ae015e002400e4081006e02a400400418124025203fc080010a022e0460091011c01ce002800600060122024005c810b0170062004d8187006c0180090811b015e05b40b400c001bc00000a9815401be028c0928059030c04740ab8159014c05c00ad00a502c205600ab011e⟩, ⟨0xdeb84001d60e006082600e2020,74,0x16002e014402fc05d8103010c021403a0075002c0148028809d014e004c036806e002a0088013000f0074016c0c4810b017002e40c400910136061c003000c006c04580920125025204a807f81000214045c08c015a0000030006f015302a8028c06f80e702d005b40480170015e03e40300059030c04740ab8159014c048408d80a502c205600ab011e⟩, ⟨0x1a9cca403ac19e0c906082a0132091,2,0xb000ea⟩, ⟨0x1bd7d91e9b82000eb0660324182099048821c0fa0710278134052005,20,0x1e002cc0b5017e00ca0274053801e012c026009301280254045c08c011f00c0048408d8091⟩, ⟨0x1bab08003ac1820b8058028013208804381f00c0040,19,0x2d8052014c01a004e403f0081023205600ab011e021602e00810152010602e4091011c⟩, ⟨0x9c02000fd07c83ac1920c104c824410e07c,9,0x14c026002d4066010202a402e4091011c⟩, ⟨0x37afb23d370ab052027012c03ac19807102e014009a044014809c040005,27,0xa40220079022a055403a806100a2013803100a70056007809400ff0200042808b81180242046c005000d00dc0548091011c⟩, ⟨0xdebec8f4dc29008003ac1980c906082a013209104381c40c004f0268100040005,41,0xca01b604b4098814e029a02480b1818f000e0054001805c01660638035818d020401b80a9001a0106049409301220238047c07380c3001403e403001210236024405c80b80318016408e815a⟩, ⟨0xd91e9b826810007c83ac1920c1058026412208703e0104052005,17,0xe201ac032006d012d026205380a680b7003203c007700b401ce030c05c015a⟩, ⟨0x37ae0f80758380150071030014009a041,29,0xa7012e005802e8063010e02cc092812a022e0460090811b014a05600ab011e0000054c0aa00df014602bc02d8059023a055c0ac80a6⟩, ⟨0x6f5c2000eb07003040e2020,47,0x25c0538066002c057c04301910324016c0c8018c0122026c0c5818a00c001640c300af022c0494093012a022e0460090811b014a056000000c001bc054c0aa011d02ae056405180df02d005b40480170014c05840ab011e⟩, ⟨0xdeb89381d60e005402600fa079030008003e00c,20,0x13e00a801e003d0018004401b01240000054c0aa011d02ae056405300df014601f0091011c⟩, ⟨0x37ae1000758380182020,69,0x7000da028406d807f01580650059811301fa02ac02180f201ba02d806300c70192039006c00e0025c04fc098813d029805200a38146028a040407480eb015a064c09580ff0200042808b811902340480091011c02b402940ac00e7018605b406000de02d00028048017002ac0478000015302a804740ab8159014c037c0518161⟩, ⟨0x2650fc07d835019e08003e41d00e606b02e01600a9050027c13408e044021c05001e,10,0x830109008401c806980d200ae01600370102⟩, ⟨0x6f5c2000eb0700304152098,86,0x5900bd01e8013005f0050012605bc030019601fc02cc0bf008a013a0050053802b003c0280048814a026c05400a48133003e026c09d0138013002b407180cd01f402000b600d702d603a0094012a022e046008d01200242046c0ad00a502b0039c061816d001402400b80156023c000002380c60092030006f01530146037c0b4006e020405440418038024404700220037006c055008e815702b202980b08195⟩, ⟨0xdebec8f4dc29013809382000eb06603041600a8050027c0e20670278134048008,35,0x2cc05e017e02a0024c04c0138017203cc081811500e601d003a8027012202740300125025403fc080010a0242046c0ad010c00dc04080a88122023803e402c811d⟩, ⟨0x37ae1000758380182098,61,0x12f0290036008080eb015a066004d80a7019a0074035815e002400080030059032e01b80a880440106031801b8038009200d808b01170230046408d01200242046c091011c014a056007380c302da030006f0168001402400b80156023c00000a98154023a055c0ac80a601be028c0b08195⟩, ⟨0x364617008003ac1980c906082c015209904381f40e206e0280134042005,7,0x6c022816201e002cc0bf0098⟩, ⟨0x6f5c2000eb0700304152071,44,0xbe018002301840300066804e80a7003c0244094012a022e0460090811b02b402940ac0000012005c002381950332026c06680e801ce05a006000de02a6055008e815702b2028c06f816d02ac04780530161⟩, ⟨0x37ae10007583801820a9,24,0x19603f4056819b01d00480052815802ac047806000de02a6055008e815702b20298051816101be05a00b68199⟩, ⟨0x37afb23d3704001d60c906082a013209104381f00d00670300100042005,34,0x41013b00e604c802880d9002a033c02e00ec00d60128059810200dc06340c701520034020c092812601fe048808e011f01ce030c02c811d0172042c05c015a⟩, ⟨0x37afb23d3704001d60cc0648304150099048821c0e20600278134042005,18,0x2f8046033a0274053801e00c0063004881280254045c08c01210236011c02c811d⟩, ⟨0x1bd708003ac1c00c1,40,0x1b00318097004a028e057408080e901d602b40cf009b031606700cc8195012005c0061816d02d0046408d0120014a05600ab011e0000030006f015302a804740ab8159014c028c0b080df⟩, ⟨0x6c8c4e010107583040f80490100064028008,14,0x1d8024016601b80868152017002e408d80b0024404700ad011f⟩, ⟨0x1bd707583801820710248080032011,37,0x166000805940b381a000f205540308083006400c40040020011600cc09180ff02000428052815802ac04780cf800c00120014000015302a804740ab8159014c037c0518161⟩, ⟨0x1bd713803ac1c00cf0668324152098048018009800f,53,0x2d0042010405980f501a203500ad80f102c800040870088011e0234047012402320470052815802ac04780060048001200140180000006c03100a00141027e050809a014301ca044006a80c001bc054c0aa011d02ae056405300a301be04680178114⟩, ⟨0x1bd7d3703ac19a08003e81c409a02000a0044018008,22,0x3c81550080018403d0032006200a005d007c0040025804d00990068048c09600ff02000428091011c⟩]
def os : List (Nat × Nat) := [(375,0xdeb8ab044a1f60e006782000fd07583801820b8054826811c07102e00a0040019), (376,0x6f5c2000eb07003441820a904c01c4050020), (377,0x37ae10007583801a20c105482600e2020), (378,0x6f5c1d60e0066030413007d038813c082020), (379,0x6f5c2000eb07003041520980388170050020), (380,0x2ac08003ac1c00d006603241780b005482801220710300174040019), (381,0x1bd708003ac1c00c105482600e2020), (382,0x1b230b803ac0fa07903881b80d8050), (383,0x6f5f647a6e08003ac1980c906082c0152099044021c0fa0710278134040005), (384,0x37561000758304152099048821c0f8040), (385,0xdd584001f20eb0648304152099048821c0f8028), (386,0xdd5e9b83f817808003ac1920c105c02c013209104382000f8079034019c0c0038), (387,0xab03fa0eb0648304152099049024410e028), (388,0x37ae10007583801820a904c81f00e2028), (389,0x3647a6e09a04001f20eb06482e01600a9050026412208703e0104052005), (390,0xdeb84001d60e006082a40e2020), (391,0x34dc12807803ac19e0cc064830415009104381a0032005), (392,0x6f5c1d60e0066030413007d038813c052020), (393,0x1bd708003ac1c00c104c01c4080020), (394,0xdeb84001d60e006082600e2020), (395,0x1a9cca403ac19e0c906082a0132091), (396,0x1bd7d91e9b82000eb0660324182099048821c0fa0710278134052005), (397,0x1bab08003ac1820b8058028013208804381f00c0040), (398,0x9c02000fd07c83ac1920c104c824410e07c), (399,0x37afb23d370ab052027012c03ac19807102e014009a044014809c040005), (400,0xdebec8f4dc29008003ac1980c906082a013209104381c40c004f0268100040005), (401,0xd91e9b826810007c83ac1920c1058026412208703e0104052005), (402,0x37ae0f80758380150071030014009a041), (403,0x6f5c2000eb07003040e2020), (404,0xdeb89381d60e005402600fa079030008003e00c), (405,0x37ae1000758380182020), (406,0x2650fc07d835019e08003e41d00e606b02e01600a9050027c13408e044021c05001e), (407,0x6f5c2000eb0700304152098), (408,0xdebec8f4dc29013809382000eb06603041600a8050027c0e20670278134048008), (409,0x37ae1000758380182098), (410,0x364617008003ac1980c906082c015209904381f40e206e0280134042005), (411,0x6f5c2000eb0700304152071), (412,0x37ae10007583801820a9), (413,0x37afb23d3704001d60c906082a013209104381f00d00670300100042005), (414,0x37afb23d3704001d60cc0648304150099048821c0e20600278134042005), (415,0x1bd708003ac1c00c1), (416,0x6c8c4e010107583040f80490100064028008), (417,0x1bd707583801820710248080032011), (418,0x1bd713803ac1c00cf0668324152098048018009800f), (419,0x1bd7d3703ac19a08003e81c409a02000a0044018008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 375 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x22f116c87643921b109484641e20a90487c03481a20ce86703201830ba45d02da14d89f84f82780f807b83d61d90ea07343961bb0a5852427813b0930468228112088841c20610207e83f01ea0dc06c03281900c6060025c12608a04081f00ea06d026011406a027 else (if page<2 then 0x453a299148871432214506c82c4081fa8fae7cf3e69ec8f2c78d3c49da4ebc75b3961c74e3470d3801bfcdfc6f03741aa4d0c6613271934c8c63c31a189cc4c61d3011800bfe5ef2e6172cb745b82db16d4b645b12d415d8ae656c2b29560a9c49624a122491045f else 0x64db26992cc8c64432098dec6d635b1958a0c286113079832c0c5feafd97e4be95d4ae8d736b955bbad11686b41591abd9556a8a52aa89d43ca19506a8193fe9ea4f4279d3c89e14ec27593aa9cf4e2a70137c97a4b7a4c9246922475a39d1b48d9464a2f516e8ab)) else (if page<4 then 0x80ebff1ff6ff47f83fa1fb8fdb7d0bdf9ee8f717b23d8de74f2f796bc91e36ecd7443a19d06e7b73ab995c46e17704b821bfade76f0b729b24d8e6c1b5edaf2d706b73595ab8d576a6b4d5a68d31697b48da3cd1c68d3449a20d0b68534199f2cf6678b3799bacc4 else (if page<5 then 0x9bdcdbe6dd36c9b5cda66d13679a84cfe665330995cca664f32698f4c766392ff978cb7a5592a5938c9aa4af23d918485e4151fc8fcc7de3eb1f28f8c7c23df1e18ecc70229514289ac4ba24b11f87d43c61c90be85ec2be12b09084241ee0db06a834419e07f034 else 0x5e06f0177fbb8ddc2edb768baadd3ae8d73fb9ddc92e2d6feb725b8edc56d6b665aa6ce364eb235916c175ceabcd0d2853428a13d096843418a0b4ffa7db3df9ef4f727b73da9eccf3e78f3c09dfcef67793ab9c84e36719386))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5182 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5182 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5182 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5182 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 27, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5182 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 347) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg347 : ∀ k : Fin 1, 5424 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 5567 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (347+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 348) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5424+(i-5424)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-5424) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg348 : ∀ k : Fin 1, 5567 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 5629 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (348+k.val)-5567) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 349) : 5567 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5567) := by
  have h := origin6Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5567 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-5567) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5567+(i-5567)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-5567) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg349 : ∀ k : Fin 1, 5629 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 5683 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (349+k.val)-5629) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 350) : 5629 ≤ seedRef (i) ∧ seedRef (i) < 5683 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-5629) := by
  have h := origin7Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5629 ≤ i) (hi : i < 5683) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-5629) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5629+(i-5629)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-5629) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg350 : ∀ k : Fin 3, 5683 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 5737 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (350+k.val)-5683) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 353) : 5683 ≤ seedRef (i) ∧ seedRef (i) < 5737 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5683) := by
  have h := origin8Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5683 ≤ i) (hi : i < 5737) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-5683) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5683+(i-5683)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-5683) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg353 : ∀ k : Fin 1, 5737 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 5791 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (353+k.val)-5737) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 354) : 5737 ≤ seedRef (i) ∧ seedRef (i) < 5791 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5737) := by
  have h := origin9Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5737 ≤ i) (hi : i < 5791) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-5737) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5737+(i-5737)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-5737) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg354 : ∀ k : Fin 1, 5791 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 5835 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (354+k.val)-5791) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 355) : 5791 ≤ seedRef (i) ∧ seedRef (i) < 5835 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5791) := by
  have h := origin10Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5791 ≤ i) (hi : i < 5835) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (i-5791) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5791+(i-5791)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt10 (i-5791) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg355 : ∀ k : Fin 5, 5835 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 5878 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (355+k.val)-5835) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 360) : 5835 ≤ seedRef (i) ∧ seedRef (i) < 5878 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-5835) := by
  have h := origin11Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5835 ≤ i) (hi : i < 5878) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (i-5835) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 5835+(i-5835)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt11 (i-5835) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg360 : ∀ k : Fin 2, 5878 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 5919 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (360+k.val)-5878) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 362) : 5878 ≤ seedRef (i) ∧ seedRef (i) < 5919 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-5878) := by
  have h := origin12Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5878 ≤ i) (hi : i < 5919) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (i-5878) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 5878+(i-5878)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt12 (i-5878) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg362 : ∀ k : Fin 5, 5919 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 5972 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (362+k.val)-5919) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 367) : 5919 ≤ seedRef (i) ∧ seedRef (i) < 5972 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (i)-5919) := by
  have h := origin13Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 5919 ≤ i) (hi : i < 5972) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13) (i-5919) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 5919+(i-5919)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt13 (i-5919) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg367 : ∀ k : Fin 8, 5972 ≤ seedRef (367+k.val) ∧ seedRef (367+k.val) < 6018 ∧ seedMask (367+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (367+k.val)-5972) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 367 ≤ i) (hi : i < 375) : 5972 ≤ seedRef (i) ∧ seedRef (i) < 6018 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (i)-5972) := by
  have h := origin14Pg367 ⟨i-367,by omega⟩
  rw [show 367+(i-367)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 5972 ≤ i) (hi : i < 6018) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh14) (i-5972) := by
  simpa only [show 5972+(i-5972)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt14 (i-5972) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6018, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs353 : i < 353
  · by_cases hs348 : i < 348
    · by_cases hs347 : i < 347
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs349 : i < 349
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs350 : i < 350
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
  · by_cases hs360 : i < 360
    · by_cases hs354 : i < 354
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs355 : i < 355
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
    · by_cases hs362 : i < 362
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs367 : i < 367
        · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin13Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin14Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh15]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State15]
  by_cases h : i<6018
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6018 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6018) hj
    change Sat f (wantedMask (i-6018))
    rw [q]
    exact outGood f good _ hj
