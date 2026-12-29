import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xcbb0248114004, 0xe005, 0xdeb819409202900a0030010005, 0x12805401a008203501800a4010005, 0x34012005, 0x148064012005, 0x248064012005, 0x2480a4012005, 0x1b2307581600a00490220064018005, 0x9401a005, 0x11401a005, 0x13401a005, 0x6402a005, 0x15402a005, 0x9402a00d003501800a4032005, 0x34dc2ac09403ac1620910340100032005, 0x6c8f3cc2ac0e004001f20eb06082f01400910388100032005, 0x6f5c19805c02d814009e04d01e008003e005, 0x11404a005, 0x9402a00d003801800a404c005, 0x36a5b230b804a01e00eb05402000ce05001c00c0052005, 0x6c8c1d60a803e81c40a004f02480c0052005, 0x37ae04d02480d4052005, 0x3647a6e09a03f41ea0eb03c0104052005, 0xa401a00b00500268124052005, 0xd9183ac0e20580278124052005, 0x36fba6e13804d01d60c105c8264052005, 0x1b2307582000e20580268124060005, 0x26812408a005, 0x3591a6d066032008a005, 0x53019807d0388134092005, 0xa603300e206502e014009a005, 0x23008a03c812405202000c8028010006, 0x10e831814c096047022010e006, 0x4600f202000c8058028008, 0x1b2307c03ac0b00410100064028008, 0x3370270132046013c0980148080028008, 0x9402a00d00380148098048008, 0x9402a00d003801800a4048008, 0xa4019c0a004f0248110052008, 0x5200d00500248118088008, 0x5200e20670278124088008, 0x1d600b, 0x6f5c0b803c010006802800c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x4200d, 0xcdc06401820a9046021c03c010, 0x122011, 0x6f5c0e805c02c0154088014, 0xdeb81f40f205c02c0154088014, 0x42015, 0x12e017, 0x359027007583701b00d0048821c098018, 0x66e0130018, 0x8403e019, 0x2c80e4042019, 0x104042019, 0x2080e4052019, 0x3c8104072019, 0x3c8164092019, 0x3c81640aa019, 0x132019, 0x16c07601b, 0x66e013c01e, 0x49e01e, 0x10404201f, 0xa0020008203e01e00e0060020, 0x3591a9bcdc047812208f043816c07c020, 0x608104062021, 0x608204082021, 0xeb0700278082021, 0xba021, 0xeb0700278130021, 0x6f5c0e806c0340194088024, 0x3380dc052027, 0x19c08e027, 0x6798150028, 0x3880c405a029, 0x3880c405e029, 0x388104062029, 0x3c8104072029, 0x1b2307581a4092029, 0x36a5b2307581c40d2029, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x3e81c40da02d, 0x1b2307581f40e2068028013c082030, 0x1b2307582000fa071034014009e030, 0x1b2307582000fa079038814009e030, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x5c010007103701b00d0030, 0x60810407e031, 0x1a1407581c4082031, 0x3881b40a2031, 0x162031, 0x7f41d60c105e02d4150099049024410e034, 0x22107a03ac1780b805b02d4128034, 0x34dc0ba05a02b8158034, 0x4ca034, 0x3e81d40ca035, 0x6eac3f810007581e40ea035, 0x4ce036, 0xd37690417403a, 0x3e81ec0b603b, 0xbe03f010007d03a01b00b803c, 0x1f408203d, 0x17e03f, 0xe004001820b50548280122040, 0x155093838010006082a4122040, 0xe004001f20c105a82c0140040, 0xe004001820bc05c02c0140040, 0x15507002000c105c02c0140040, 0x4e2040, 0x4081f40e2041, 0x1f00f00758380102041, 0x9c0182041, 0x5200d0058028012408c044, 0xa401e40ce058028013c092044, 0x18a045, 0x2b813c092047, 0x1640ae047, 0x1bc0ce047, 0x18e047, 0xd4e69b4190048, 0x28813c09a049, 0x38814409a049, 0x1b2307581c40d2049, 0x2d813c09a04b, 0xeb06e033c19a0a0048822010e04c, 0xeb06e034019a0a0048823811004c, 0x7703b01cc0d006783341940c8062024811204c, 0xe603b01b80cd065031011804c, 0xe603b01b80d0066832811804c, 0xfd075834019a0b0050024812204c, 0x1ac807583701a00c1054824812204c, 0x7301d60dc066832412204c, 0x6b203981c4075836c12204c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0x6b204420eb06a034019004c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0xeb068817409e04d, 0x1740b604d, 0x3e81b40ca04d, 0x93c19a04d, 0x99019a04d, 0x9c419a04d, 0xd646a6c19c04e, 0x3881bc0a204f, 0x1d60e006703200e2051, 0x1a2051, 0x1d60e003001680ac054, 0x3e81e40ea055, 0x1ae057, 0x1b2059, 0x6eac1f808003e81e80e805c, 0x1ba05d, 0xc883ac1c00dd06d033418a0a004c822010e060, 0x758380126060, 0xd916b1c1c0060, 0x6b241c0060, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x1d40da065, 0x36a5b2307581e40e2069, 0x1d2069, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x4081f40f2071, 0x1e2071, 0x1ea075, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x364610007c83ac1d00d805e02e016a07c, 0xdd587f02000f907582f016a07c, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x55a07c, 0x6eac3fc100075837817c07e, 0xff04001fe0fa07b03b817c07e, 0x6eac1fc07e, 0x6520114086, 0x1560aa84400d805c02c01520a004c8244110087, 0x548244112087, 0x648244112087, 0x1c106c02e01600a004c8244114087, 0x6c034013e09904a0244118087, 0x6401820a904f8244118087, 0x1f1075834019e0b0050024411c087, 0x4f824411e087, 0x67824411e087, 0x25c11e087, 0xf883401820b00548264122087, 0x3ac19e0c90580280122087, 0x6401a00cf05802a4122087, 0x1d60dd0678324122087, 0x6601b00b80500264128087, 0x6601b00b805a8280132087, 0x5b82a414e087, 0x7201f20d70680324152087, 0x6b832418e087, 0x6401a00b00500244118088, 0x3200d0058024411c088, 0x64019a0c90580280122088, 0x6401a00cd0580280122088, 0x7201d00d8068032418c088, 0x8741dc0eb068033c124089, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x12a08d, 0x1ba08d, 0x7381dc0d0067832818c08e, 0x7341a00cd0580280124091, 0x6601700a904c8258128091, 0x304142091, 0x6082c4152091, 0x788304162091, 0x688334192091, 0x68833c19a091, 0x78834419a091, 0x78834419e091, 0x1ba095, 0x6082e4152099, 0x7c8364192099, 0x49e09e, 0x7482e41520a7, 0x7a01e00e907303901900a8, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x4ca0b4, 0x7c83041720b5, 0x30417a0b5, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x3f41820bd, 0x15509c01820bd, 0x1c407203501900c5, 0x3e80fc07c03d41c80c5, 0x1d60cb, 0x3741aa0cd, 0x3741b60cd, 0x3f41ba0cd, 0x3dc1be0d7, 0x7f83e41ee0d7, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae171, 0x37ae17d, 0x438191, 0x440191, 0x452191, 0x45a191, 0x44a199, 0x450199, 0x4401c1, 0x4581c1, 0x4621c1, 0x4381c5, 0x4601c5, 0x4601c9, 0x4381cd, 0x4521cd, 0x43a1cf, 0x44a1e9, 0x4601e9, 0x4401f1, 0x4581f1, 0x4601f1, 0x4601f5, 0x4421fd, 0x4481fd, 0x4501fd, 0x4601fd, 0x4601ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x358e0e006d03581a8060, 0x2ac148096049c10007f83d81d60c105a8280098040, 0x3539948075834019e0c906082a0132091, 0x69b823010007583401820a804c02441180880438160040005, 0x1d60d006783341900a0048822010e04c, 0x1bd70758380182061, 0x10007883ac1d00c1054826410e028, 0xd91eb202900f1075834419006802c0140010005, 0x37561fc08003ac0ba04d, 0x6f5c0fa05b01d808002800c, 0x3ac1c006002d0164092019, 0x37ae1000758380182090, 0xd37070023010007583041520910200080032008, 0x37afb23d3703ac0fa071034016c0a004f020808002800c, 0x3757ac80a604001d60c105482641220870388124080005, 0xdd584001d60d806082a4132091047021c0f8028, 0x6f5c3f810007583801b20cc04c81f00e2068030014008e041, 0xdebec8f59010007583441900c105482641220870380180010005, 0xeb06882440f207003001680b2049, 0x1bd708003ac1c00d10640304152020]
def ts : List Step := [⟨0x6f5f647a6e07582a00fa07102d814009e0490100050018005,12,0x2680150034004f009c050c00a80ed01dc03cc0268106⟩, ⟨0x1bd7d91e9b82000eb06682a011807102d814009e0490100050018005,23,0x48c042812d01f802c805a814e003801e001480a4000404480800101020403e408501040272001c0268106⟩, ⟨0x37afb23d3704001f20eb06683041500a003e81c40a004f0248110048005,35,0x4ac07a00fc02380430037813101ec018c032007200ca02b402800600094005405280ed01dc03cc081010b020a01480520027000e01340830112020204280820100⟩, ⟨0xdeb84001d60e006883341820a80388124040019,47,0x9801d00500020047809700f5016402d405b0150001200280a781440032025807080d7021e04e406e81450132014800600af004000040868007000004c809980d5014200a80268106026c04e005180a2027e04dc09a8107⟩, ⟨0x37ae10007583801a20c806081c4040019,49,0xe9024a02c009600f1016203d404e8063016a006000b001e011c05440578020021a044808980ed01dc03cc0800101005404e40008099000e0000099013301aa0284029004d029a041809b00a2026e04d403e8138014604fc08380ac⟩, ⟨0x36fba6e09a04001d60d8060826412208703880c4052005,10,0x3880be003401c8028006001aa042c08280dd⟩, ⟨0x34dc1fd07583041780a804c8248122034,11,0x18403180ed01dc03cc05d00d4026404cc08300d5⟩, ⟨0x37afb23d6404001d60d1066830415009904902440e2049,41,0xf0019404c400d00720006055008d012c01ea02c805a80b6002a054c04e8019012c038408781100216041409a81070272042005d00d401ba02640038000026404cc06a8052009a041809b0138⟩, ⟨0x1bd708003ac1c00d106403040e2020,65,0x1400a2029003a0017003e02c405a014200e4054c030813101ea02740318064016a02d800c0016003c02380aa803602a402b008781100224044c08a00ed01dc03cc08001010214041008581050272042000000ba01a804c809980a101aa051404c8052009a05340830136014404dc09a807d0270028c09f8107⟩, ⟨0xdeb84001d60e00688320182020,47,0x3404d000201020290016007a004e0240014000b012c0074047014101c60388055015600a4001c026814d013204480898100020204240850104014404dc09a8000026404cc083013601aa02840a2807d0270028c09f8107⟩, ⟨0x35900eb06803341900c1054824812204c,16,0x1f40234044011701a202f005d00d4026404cc08301360270035406e80de⟩, ⟨0x3590100075834019a0c806082a4124091,21,0x7500dc02540498158023a0464068810b020a037405e00ba01a804c80998106026c04e006a80de⟩, ⟨0x37ae0eb07003401980b005482440d00600280124088019,35,0x49006d01160186031c04b00810058024403e01440050002000301120226040c07c80a2026e02e806a000b011c04d40838000026404cc08301360270028c06a80a1⟩, ⟨0x1bab08003ac1b00d005c02c01520a004c824410e07c,14,0x8c011b019c032406c80e4016604ac05d81020216041405e00b6⟩, ⟨0xdeb84001d60e006803301820a90388140092044,44,0x1b8031006c00cf01ac046008d012e025a04b00a50076013a056c0a400e5006c0568089013901ba02f005d00d401bc051404000a2026e00780470135020e044c00001320266041809b013801460354050813f⟩, ⟨0x6f5c2000eb07003401980c105481c4092044,7,0x1fc0ae008e014604fc09a8107⟩, ⟨0xdeb84001d60e00640304152020,56,0x2880044004006b00fc01000a300b3012c030800300d9018e033c0a1003601ac047808c812b018a04a4094012701520574005801d011c056406f00bc021a04080828139014404dc09a8000017403500990133020c04d805080d501ba051403e8138014604fc0838157⟩, ⟨0x1d60d006783341900a0049024410e04c,14,0x7d008601ee048808f808401a604f808001010204040c07c80d7⟩, ⟨0x37afb23d6404001d60d006683201820a804902440e205b0280130040019,37,0x123010c04b407e00b2016a0540004800a029e02580af810201f204d409c80ba01a8037406b800c015e0080000810d000e01f40838000026404cc06a802a009a041809b0138⟩, ⟨0x37ae0cd0268124052005,3,0x19000b0094⟩, ⟨0x37ae100075838019a0c806081c4040019,29,0x14402c0026000c809602be05840ab80dd028a02e806a007d009a057800001320266041809b01380146035405080a2027e04dc09a8107⟩, ⟨0xdd584001d60d006682300f804c,8,0x246021809680fc016402d408100f9⟩, ⟨0x1bd708003ac1c00cd06403040e2020,37,0x153013a005401b0019013005880880108012c057c06e80ba01a8058c0b0804d02bc01f400001320266041809b01380146035405080d7028a055c09c80a2027e04dc09a8107⟩, ⟨0xdeb84001d60e00668320182020,19,0x4a406b00ef01be02a80b200d70204040c08480a1014404fc09b8135020e03740a28157⟩, ⟨0xdebec8c1d60a8024811c0820300148064018005,13,0x4c0148004c001003a0018043c0800101021404100038052⟩, ⟨0x37ae10007583801980c105401c4092044,57,0x1400a2029003a00af003e02c40a10154006c05980280072026200a005b007f003c02b00878112022604500800101021404100858105027205140038052014404dc005806401e4018c00b008e026a041c0268000026404cc08300d5014203b809b0138014604fc07980ed⟩, ⟨0xf883ac1a00cf0580280122087,2,0x6080c3⟩, ⟨0x6f5c2000eb0700320182020,56,0x1240290016802700fc02580b400b301b2050806b012b0252049c07780df0154059c005801d011c0594003804d02bc055c0890113020004040810103020a042408501040272028809b8135000002e806a01320266041809b00a101aa03740a2807d0270028c09f8107⟩, ⟨0x66e02000eb0700304152098048823010e021,11,0x47403701190082030001b8039009200d80858105⟩, ⟨0x3647ac80a604001d60e006683201820a904902440e2021,29,0x12b0164045c02b802f008a01080a4016a012c038404c8159026a04e400000ba01a804c80998106026c0354018008000fa04e008380d7⟩, ⟨0x6f5f647ac814804001d60d1066830415009204881c4092021,58,0x5700f401f804ac086011c011e01bc03380f00096018009800f6004a0098057804100e4004801e0038006e00e40148019006c02580aa80e1021e0448081010b020a04d408380dd010003ac0b080a4000400b80198007009a00000990133020c04d809c00d5020204280820100⟩, ⟨0xdeb84001d60e00668320182071,50,0x4600db00f001800148015013002580b1815f02d802900b08002000e01340b580d701fe044808981000202040807c810a020804e40510137026a000005d00d4026404cc08301360142035406e814500fa04e0051813f020e00b80198169⟩, ⟨0xdd5e6e02000eb0700304152098048821c0f8021,13,0x11e025c01b8059804101b200dc01c816a006c04080858105⟩, ⟨0x6f5c2000eb0700320182071,50,0x38028029201ec04e805a003603080228047008c05200b700a402ce007c03f801e003a02380b680800224044c08a0100020204280820139014404dc09a8000017403500990133020c04d805080d5028a01f409c00a3027e041c0240169⟩, ⟨0x8003c41d60cd0580280124091,7,0x4a406b00ef01c4035c0810103⟩, ⟨0xeb07001800b4050024811003200c,15,0x51000400a2026e04d40838000026404cc08301360270028c06a80a1⟩, ⟨0xdeb84001d60e006883201820a9,58,0x1880a60134029003c807700ec053005780ec01500500003814b006c05c40408096005a00b007180990224044c08001010214041005d00d400fa00b8019804802d2023800e817001be02a80b780a2026e04d408480dd028a00000990133020c04d809c00d50142028c09f8107⟩, ⟨0x6f5c2000eb07003201820a9,32,0x184033c0248119018a04a007781720178040808180ba01a804c80998106026c04e005180a101aa05a406f80aa02de028809f8137026a041c0848145⟩, ⟨0x6b2353614807883441220670248110052008,4,0x12c009c0718099⟩, ⟨0x37ae10007583801900c1,47,0x9c03f009602d003bc0ba00a40004001c0268173003a02380b800df015405bc019802e02d201f40890100020204080818109021404100510137026a041c00000ba01a804c80998106026c04e005180a1027e035406e8145⟩, ⟨0x37ae22110e87f03901c008003f01f00f407583801a00c606082f015209403e81c40b80560188080032008,50,0x31806200cc03a0065809e004201a402200680134034809a0034007a027402f005d0044008c0a3010d021c03b407700f30272000405e8175017403500a2800c000004c80998106026c04e005180d5014202ac05780a2027e04dc09a8107⟩, ⟨0x1560aa838010006082a4122040,5,0xf0026201b403900dd⟩, ⟨0x6f5c2000eb07003341820a90280130040019,75,0xc801e809a028e05dc002017600b202ac05380f8015e0334066009c027401e007d00e4013e0430045008b011802240438100020403e408501040216041406d8096018c045c08b00aa02e0042409081200254047408c80d0017a02e806a00b2025c035806f00d701ba03800ba81450272028809b8135020e003000001320266041809b013801460354050813f⟩, ⟨0x15507002000cd06082a412204d,4,0xea01b804a8093⟩, ⟨0x6f5f757a6e0ff04001d60d703e81c40dc06802080e0060020,15,0x3f405c00b70172015402b006c00b8010c0888114020604140358073⟩, ⟨0xdeb84001d60e00668304152020,89,0x3f013401a0015809b02680010035005e02ec017c0bd003b014e03e00578097019a033004e007300d605e0006013a02ee00d805000fa01c8027c086008a01160230044808702f202c808e812f02540480090812e0154046408b0117012c036c06b017001a0031806f011501e6040008100f902120428082010b020a04e40510137026a041c00000dd017a02e806a01320266041809b01380146028409f80d501ae03800ba8145⟩, ⟨0x75833c19a0c9050024410e04c,3,0x20806400bd⟩, ⟨0xd9183ac0fa071028013c082029,5,0x5000ae014c0850104⟩, ⟨0x4001d60e006c03341920c105802a01220710300130080019,44,0x1a40334075013a002003e8045011d0218022409301200242046404380db01ac03400800101014404dc09a81070000037405e80ba01a804c80998106026c04e005180a101aa035c07000ac01ec01c80858105⟩, ⟨0x6f5c2000eb07003341820980388130080020,45,0xc20106009007e006402180038007806002fc0274002800c027a00d8086810f0000037405e80ba01a804c809980a101aa035c0700175028a014c0850104009a05ec08301360270028c051013f026e04d40838072⟩, ⟨0x2000cd06483041780b80580244110040,5,0x11d023201c006800dd⟩, ⟨0x37ae100075838019a0c10388140098020,64,0x1e004ec09880fe01ce043009d00bf01f603f007d00e4006a039805780b90156016c02c0060030000f800d017f01ec01c80be809602f8058c07f81100216041409c81080000037405e80ba01a804c809980a101aa035c0700175028a03ac029810a020801340bd8106026c04e005180a2027e04dc09a8107⟩, ⟨0x353994815604a01d60d006783241820a804881a0080005,10,0x1b000f027803180998106026c02e806a80dd⟩]
def os : List (Nat × Nat) := [(334,0x6f5f647a6e07582a00fa07102d814009e0490100050018005), (335,0x1bd7d91e9b82000eb06682a011807102d814009e0490100050018005), (336,0x37afb23d3704001f20eb06683041500a003e81c40a004f0248110048005), (337,0xdeb84001d60e006883341820a80388124040019), (338,0x37ae10007583801a20c806081c4040019), (339,0x36fba6e09a04001d60d8060826412208703880c4052005), (340,0x34dc1fd07583041780a804c8248122034), (341,0x37afb23d6404001d60d1066830415009904902440e2049), (342,0x1bd708003ac1c00d106403040e2020), (343,0xdeb84001d60e00688320182020), (344,0x35900eb06803341900c1054824812204c), (345,0x3590100075834019a0c806082a4124091), (346,0x37ae0eb07003401980b005482440d00600280124088019), (347,0x1bab08003ac1b00d005c02c01520a004c824410e07c), (348,0xdeb84001d60e006803301820a90388140092044), (349,0x6f5c2000eb07003401980c105481c4092044), (350,0xdeb84001d60e00640304152020), (351,0x1d60d006783341900a0049024410e04c), (352,0x37afb23d6404001d60d006683201820a804902440e205b0280130040019), (353,0x37ae0cd0268124052005), (354,0x37ae100075838019a0c806081c4040019), (355,0xdd584001d60d006682300f804c), (356,0x1bd708003ac1c00cd06403040e2020), (357,0xdeb84001d60e00668320182020), (358,0xdebec8c1d60a8024811c0820300148064018005), (359,0x37ae10007583801980c105401c4092044), (360,0xf883ac1a00cf0580280122087), (361,0x6f5c2000eb0700320182020), (362,0x66e02000eb0700304152098048823010e021), (363,0x3647ac80a604001d60e006683201820a904902440e2021), (364,0x6f5f647ac814804001d60d1066830415009204881c4092021), (365,0xdeb84001d60e00668320182071), (366,0xdd5e6e02000eb0700304152098048821c0f8021), (367,0x6f5c2000eb0700320182071), (368,0x8003c41d60cd0580280124091), (369,0xeb07001800b4050024811003200c), (370,0xdeb84001d60e006883201820a9), (371,0x6f5c2000eb07003201820a9), (372,0x6b2353614807883441220670248110052008), (373,0x37ae10007583801900c1), (374,0x37ae22110e87f03901c008003f01f00f407583801a00c606082f015209403e81c40b80560188080032008), (375,0x1560aa838010006082a4122040), (376,0x6f5c2000eb07003341820a90280130040019), (377,0x15507002000cd06082a412204d), (378,0x6f5f757a6e0ff04001d60d703e81c40dc06802080e0060020), (379,0xdeb84001d60e00668304152020), (380,0x75833c19a0c9050024410e04c), (381,0xd9183ac0fa071028013c082029), (382,0x4001d60e006c03341920c105802a01220710300130080019), (383,0x6f5c2000eb07003341820980388130080020), (384,0x2000cd06483041780b80580244110040), (385,0x37ae100075838019a0c10388140098020), (386,0x353994815604a01d60d006783241820a804881a0080005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 334 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x22f1108872436217909483c41d20a904880a3e41cd8e447203511870ab853629613c09a83f21f60fa07b83d61e20ee072c2dc1530a4850827e138094046822c11508a043821010708184081c60dd06e03601960c604b825812808f04001f40f807403300e4052027 else (if page<2 then 0x4aa254929c93a49c24d125092248124011fe8eb46ca32516e8b5459a2b1156892432216507a8363eb9e98f407693af1d64e9c72c3909c74e347073811c00dec6f33739ab8d28686330995cc8c63431618a8c4c5cb2dd1608ae65652ae1560a9c514279929892c494 else 0x67db3e59e2cf066f3311934c9664831bd8dac6b632b175898c4a6113085832bfd5fb2fc97deba95d1ae29712b775a22d0d646b09570ab21556a8a53aa9554a6a5050a2835406a014ffa7a53c89d64e9a73d3989c54e1a6f13729b74db26c53589aa4d2a6692f496f)) else (if page<4 then 0x8e046563231538a8c54228510287742fa17b0bb857c1b60d506781fc0d203b0027ee3f6dfaefc47b1bcbde36edd7473a31d14e85741b9edceae65731b88dc2ee08703b79dbc2dca6d1b64daecd756b835a9abad576a6b501a52d246913479a2ed0a684b419a02cfd else (if page<5 then 0xb38d97acb764eb23d5e6869429a14509e84b421a0c505a7fd3ed9f24f7a7b93db9ed4f1a7813bf9de4eba75738b9c44e166fd3729b6cdb26d73689944c9e63b31c98d4c665ff2de952ca5e50926a92bc91247b21b90bc82a3f91f98fbc7d63e51f18f847be3c31d9 else 0x2e3d71db8e5c5ee2d70ab825c06dfd6e3b715b32d5f6ae))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 58, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 314) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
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
theorem origin5Pg314 : ∀ k : Fin 1, 5424 ≤ seedRef (314+k.val) ∧ seedRef (314+k.val) < 5567 ∧ seedMask (314+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (314+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 314 ≤ i) (hi : i < 315) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg314 ⟨i-314,by omega⟩
  rw [show 314+(i-314)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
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
theorem origin8Pg315 : ∀ k : Fin 4, 5683 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 5737 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (315+k.val)-5683) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 319) : 5683 ≤ seedRef (i) ∧ seedRef (i) < 5737 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5683) := by
  have h := origin8Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5683 ≤ i) (hi : i < 5737) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-5683) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5683+(i-5683)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-5683) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg319 : ∀ k : Fin 1, 5737 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 5791 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (319+k.val)-5737) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 320) : 5737 ≤ seedRef (i) ∧ seedRef (i) < 5791 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5737) := by
  have h := origin9Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5737 ≤ i) (hi : i < 5791) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-5737) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5737+(i-5737)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-5737) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg320 : ∀ k : Fin 2, 5791 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5835 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (320+k.val)-5791) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 320 ≤ i) (hi : i < 322) : 5791 ≤ seedRef (i) ∧ seedRef (i) < 5835 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5791) := by
  have h := origin10Pg320 ⟨i-320,by omega⟩
  rw [show 320+(i-320)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5791 ≤ i) (hi : i < 5835) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) (i-5791) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5791+(i-5791)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt10 (i-5791) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg322 : ∀ k : Fin 3, 5835 ≤ seedRef (322+k.val) ∧ seedRef (322+k.val) < 5878 ∧ seedMask (322+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (322+k.val)-5835) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 322 ≤ i) (hi : i < 325) : 5835 ≤ seedRef (i) ∧ seedRef (i) < 5878 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-5835) := by
  have h := origin11Pg322 ⟨i-322,by omega⟩
  rw [show 322+(i-322)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5835 ≤ i) (hi : i < 5878) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (i-5835) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 5835+(i-5835)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt11 (i-5835) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg325 : ∀ k : Fin 9, 5878 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 5919 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (325+k.val)-5878) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 334) : 5878 ≤ seedRef (i) ∧ seedRef (i) < 5919 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-5878) := by
  have h := origin12Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5878 ≤ i) (hi : i < 5919) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (i-5878) := by
  simpa only [show 5878+(i-5878)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt12 (i-5878) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5919, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs319 : i < 319
  · by_cases hs314 : i < 314
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs315 : i < 315
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs322 : i < 322
    · by_cases hs320 : i < 320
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
    · by_cases hs325 : i < 325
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
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<53) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<53) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13]
  by_cases h : i<5919
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5919 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5919) hj
    change Sat f (wantedMask (i-5919))
    rw [q]
    exact outGood f good _ hj
