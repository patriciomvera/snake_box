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
def ws : List Nat := [0xcbb0248114004, 0x6f5c08802400a0030010005, 0x127046005202000c8058010005, 0x6c8c2500f007582a007003001780a4010005, 0x148064012005, 0x114012005, 0x9401a005, 0x13401a005, 0xd91e9b85581c008003e01d60bc05002440e20570100064028005, 0x6402a005, 0xcdc04600ae0410148080032005, 0x9382300580148080032005, 0x12805401a007003001680a4032005, 0x34dc2ac09403ac1620910340100032005, 0x6f5c19805c02d814009e04d01e008003e005, 0x1a80a404a005, 0x9402a00d003801800a404c005, 0x1b2307582a00fa07703a01c40d003801a80c0052005, 0x36fba6e13804d01d60c105c8264052005, 0x36460eb06601f40e20500268104060005, 0x2a813408a005, 0x32813408a005, 0xa603300e206502e014009a005, 0x1d60e006601c40d806002e015809e005, 0x4600b002000c8058028008, 0xcdc04601300380100058028008, 0x1b2307c03ac0b00410100064028008, 0x9402a00d003801800a4048008, 0x12805401a00ce03701a80a4048008, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x4200d, 0x5380dc05e028013c09400e, 0x11e00f, 0xcdc06401820a9046021c03c010, 0x1ac8075836c1a00a00470220098010, 0x122011, 0x4600b004101b807c032014, 0x2f011803c81c40d00570208080032014, 0x42015, 0x2b807c032017, 0x1640ae017, 0x19b806c034017c0a0048821c03c018, 0x359027007583701b00d0048821c098018, 0x66e0130018, 0x8403e019, 0x104042019, 0x2080e4052019, 0x3c8104072019, 0x3c81640aa019, 0x132019, 0xfc07601b, 0x16c07601b, 0xd806802f814009f04c824410e01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x10404201f, 0x2080fc07601f, 0x2f816c09e01f, 0xa0020008203e01e00e0060020, 0x1d60b1048810407c020, 0x3591a9bcdc047812208f043816c07c020, 0xeb0700278082021, 0xeb0700278130021, 0x6f5c0e806c0340194088024, 0x14a025, 0x3380bc052027, 0x1dc0ce027, 0x14e027, 0xfc07203881a808003e41c80d806482e016a0b0054822010e028, 0xd403a01700b0054829010e028, 0x22507583a01700b405802a410e028, 0x7042000f907583601920b805802a410e028, 0x15608943f80fd07c83ac1d00c105802a410e028, 0xd402e01600a90530290110028, 0x8003e41b00d406483181700b00548298110028, 0xd403a01700b00548298110028, 0x6798150028, 0x4b2028, 0x388104062029, 0x1c80dc06a029, 0x3c80e406a029, 0x2aa12701e4072029, 0x36a5b2307581c40d2029, 0x960152029, 0x1a1405702b005c02c, 0x3e81c40da02d, 0x1b2307582000fa071034014009e030, 0x5c00e206e03601a00a0030, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x5c010007103701b00d0030, 0xb803f40fa07503881b80d0030, 0x608104072031, 0x60810407a031, 0x1a1407581c4082031, 0x162031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x10407a035, 0x3c81d40aa035, 0x3e81d40ca035, 0x3e81e40ea035, 0x7a82d414a035, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3c81dc0ce037, 0x36460f803e81d80e406a03401900b0038, 0x364617807c03ac10007f03681a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x172039, 0xd37690417403a, 0x60810407e03d, 0x1f408203d, 0x17e03f, 0x2aa0800304152099048823010e040, 0x1a6e0e004001d60be05e02e0140040, 0x4e2040, 0x4081f40e2041, 0x1f00f00758380102041, 0x6082fc162041, 0x9c0182041, 0x368134096045, 0x18a045, 0x2d813c09a04b, 0xeb06e034019a0a0048823811004c, 0x7301d60dc066832412204c, 0x6b203981c4075836c12204c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0x1f40ba04d, 0x3e81c40da04d, 0x93c19a04d, 0x96419a04d, 0x99019a04d, 0x9c419a04d, 0xab419a04d, 0xd646a6c19c04e, 0x3881bc0a204f, 0x3881bc0ce04f, 0x5c010007103701b00d0050, 0x1d60e003001680ac054, 0x1740b2055, 0x1aa055, 0x1b2059, 0x1ba05d, 0xc883ac1c00dd06d033418a0a004c822010e060, 0x758380126060, 0x1ac707e83741ac060, 0xd916b1c1c0060, 0x6b241c0060, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x36a5b2307581e40e2069, 0x1d2069, 0x1d606b, 0xdbf6c8c1e0070, 0x4081f40f2071, 0x1e2071, 0x1d6073, 0x1b2307e83d416a078, 0xd9183e01d6078, 0x1f2079, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x55a07c, 0x6eac1fc07e, 0xab0520266132096049c07e, 0x6520114086, 0x648244112087, 0x6c034013e09904a0244118087, 0x6401820a904f8244118087, 0x4f824411e087, 0x29c11e087, 0x31c11e087, 0xab055429013809603200d004c825c122087, 0x13806601f20c90608264122087, 0x3ac19e0c90580280122087, 0x6b826412e087, 0x29c12e087, 0x6601b00b805a8280132087, 0x5b82a414e087, 0x6b832418e087, 0xc803041520a00488238118088, 0x6401a00a00488238118088, 0x64019a0c90580280122088, 0x3300c105a826412c088, 0x12c06a01d00b805802a414c088, 0x7201d00d80648318188088, 0x7201d00d80680324188088, 0xcbb652412408a, 0x7041b00b8050026412808a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x1ba08d, 0x7341a00cd0580280124091, 0x304142091, 0x6082c4152091, 0x788304162091, 0x688334192091, 0x2d4132095, 0x1ba095, 0x8c01ec0de06c035c18c096, 0x6082e416a099, 0x2701270304172099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7781fc0e006f836819c09e, 0x49e09e, 0x7f830417e09f, 0xe004001820be05e02e01600a0, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x6082e416a0a9, 0x6082e416e0a9, 0x7c83041720a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x4ca0b4, 0x6082e416e0b5, 0x7c83041720b5, 0x3ec0fe07b83981ac0b6, 0x4ce0b6, 0x7f830417e0b7, 0x7c83dc1ae0b7, 0x7e02000f907b03d01d00b8, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x1c407203501980c5, 0x7c83641ae0c9, 0x1d60cb, 0x3741aa0cd, 0x3741b60cd, 0x3f41ba0cd, 0x7f83e41ee0d7, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae14d, 0x37ae14f, 0x37ae171, 0x37ae179, 0x440191, 0x448191, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x462199, 0x4401a9, 0x44a1a9, 0x4581a9, 0x4421b3, 0x4401c1, 0x4481c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x4601c5, 0x44a1c9, 0x45a1c9, 0x4601c9, 0x4421cd, 0x43a1df, 0x4601e9, 0x44a1f9, 0x4421fd, 0x4481fd, 0x4501fd, 0x4601fd, 0x15509c04c824e, 0x4b224f, 0x9c04c8259, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x6eaf58e1fc08003e81d80bc03e01800b4054, 0x358e0e006d03581a8060, 0x4600b00380100064010005, 0x1a6e10e870036410007c83ac1bc0d806b83181820bc058829813c09904b0244110020, 0x6f5c0880350148030010005, 0x3ac1820b10488104072020, 0x2ac148096049c10007f83d81d60c105a8280098040, 0xcc83e01e00eb06c03401920a804c8244118087, 0x3539948075834019e0c906082a0132091, 0x69b823010007583401820a804c02441180880438160040005, 0x1bd70758380182061, 0x1a6e132870423010007c83ac1920b805802a410e0280100064010005, 0x6f5c0fa05b01d808002800c, 0x37ae1000758380182090, 0xd37070023010007583041520910200080032008, 0xdd584001d60d006682300f804c, 0x66e02000eb0700304152098048823010e021, 0x8003c41d60cd0580280124091, 0x37ae10007583801900c1, 0x1560aa838010006082a4122040, 0xdeb84001d60e00668304152020, 0x75833c19a0c9050024410e04c, 0x6f5c2000eb07003341820980388130080020, 0x2000cd06483041780b80580244110040, 0x37ae100075838019a0c10388140098020, 0x353994815604a01d60d006783241820a804881a0080005]
def ts : List Step := [⟨0x6f5f4dc10007803ac19a0c906082a013009204881a009a020,40,0x1bc03180740127024802000a800ca027a025c0068004028400b8082810701f203e806700b20162031c06580d100a0001c0000131026403f8064808f00ca0398046807e01e0023808180fd⟩, ⟨0x1bd7d9183ac0fa071034014009e04d01a80c0048005,12,0x8601a000a809e0124016c045010c01f203e808100fc⟩, ⟨0x1bd708003ac1c00cd06081c40a0020,55,0x2e00618110022804ac09500aa02a8018c0a800d502a602400a9000f01e001f80730065011c023c046815101f0041c08180fd0270000005900b1018e04c4099009a019203440a5814601be029402b010201f801400a680fe026a04dc04e809c028604d809a00ff⟩, ⟨0x37ae100075838019a0c104c01c4098020,58,0x4a801d012800d40a280740266001802c001b0006003001f000a0062014803d8076000800240a78142005c0414083810901c803940770000016402c406381310264026806480a500ac040807e0050029a03f809a8137013a052006580d10296051809c009c028604d809a00ff⟩, ⟨0x37afb23d6409c01fa0eb0668324140099048821c0fa0710370130060029,22,0x380055014802a006d80d9012e02d4016808200be03d8086010d020603f405900d100ac040807e0034⟩, ⟨0x36462ac14809c04b00eb06683241320910438130072029,16,0x1b602cc04380d900d802a002980540196034403280d201cc04c008180fd⟩, ⟨0x55810007803ac1c00d806683241820b805402981320910300130080020,50,0x7580da01d404f005f80bb010e049808d013a01b601e40a00112022603d407a00b3019002f401680f8026c04d007f80cb01a2037c0a700ce0068054007800b20162031c098813201fc04d409b809d0134032406900e6026001e808180fd⟩, ⟨0x37ae100075838019a0c10388130080020,62,0x380069014802a006c809702b2011c008015800ca04c0082015700c6054000900f000f403e00838108021a040c07e8100000002c806f80a500ac040807e0050029a052006580d10270027009b0091012005380a580ce028c02c40638131026403f809a81370134032409a00ff013a050c0aa8156⟩, ⟨0x1d60e006683241600a004c82440c004c,23,0x26404200850106048406680ca018403ec07980b20162031c098813201fc04d409b809d0134032406580d1⟩, ⟨0x1bd708003ac1c00cd06081c4098020,65,0x6e01b2025c016003c00e804cc02c0045008c004009f003f00fa056c04f009f00b20178029007b02b400d00ab0091012005380a401070218039007280ee01f203e805100a60270000005880c7026204c804d00c9019c032c068814b028c015808100fc00a0053407f0135026e027404e0143026c04d007f8155⟩, ⟨0xdeb84001d60e006683040e2020,29,0x1410120054c044015c02aa0158052810201f8027009b013401fe031c098813201340324068814b028c01400a680fe026a04dc04e8143⟩, ⟨0x4001e20eb0668304124091,3,0x52806800ce⟩, ⟨0x4001d60e006683241820a90488180098021,15,0x56c0a480cf0162031c098813201fc04d409b809d0134032406700cb⟩, ⟨0x1bd707583801a00cd05002601220880300130052021,33,0x80010a04f40928065021c04b4060803a00f402d4002002f0060010801700fb01e6040c07e80000162031c098813201fc04d409b809d013403240658021⟩, ⟨0x4b0100075838019a0c906082641220680300140098040,50,0x73013f026003dc06d8104027402cc07a80f601e8034c01680d9015002bc052005d00b403e008180fd0146057808081480196034409c009c026c02400a700b1018e04c409900fe026a04dc04d00c9026803fc04e803400c6056c067007a⟩, ⟨0xab04b010007c83ac1c00cd06483041700990488180098040,49,0xd401b403b007580ea017e02e0043813a0220049803c80db01ea03d008b011502240320059802d0172036407c0136026803fc06580d1029c033805880c7026204c807f0135026e027404d00c9006803c006900e6026001e808180fd⟩, ⟨0xdeb84001d60e00668304098040,60,0xe4004403480a4015005880328158026004100ab809102c2004803d00f80210043408180fd020000000a400cb027002400a700df00ac040807e006302b60580028015f02ba028c0af009c026c04d007f810101a202c805880c7026204c807f0135026e027404d00c9029603380a30143⟩, ⟨0x6f5c2000eb070033418204c,39,0x4e806c00d7004a00dc05a807d008200ec0b1815b02c001400af8026019c02c805880c7026204c807f0135026e027406480d102960574051815e028c026804e0143026c04d007f8101⟩, ⟨0x66e02000eb0700304152091046021c080021,4,0xf0052408180fd⟩, ⟨0x1bd7d91e9b82000eb06683241820a804882200d004d00c8050018005,29,0x1c00d60278073801502a000040068004020e039007280ee01f203e808100fc011e039803f00f0011c040c07e800f00a003f8032808d⟩, ⟨0x37ae100075838019a0c1,64,0x170030c0880114025604a8055015400c6054006b002e02cc02200480152001e0158028016501e001f80730065011c023c046808b01180590014802102ba028c0af00d1019603e00838101020403f008180fd0270027009b013401fe0000059014b0162031c098813201fc04d409b809d0134050c0648146⟩, ⟨0xdebec8f4dc10007583301920c1054824411808703e81c40dc06802e014009a0400140080032005,23,0x2d8060004f0220046007100e3023a0470054014701480014049802001140414085010c019c02c800380cf⟩, ⟨0xdd584001d60c1054824411808804381f0080028,22,0x2680b600d403000560110023004a4070011d0238046c0730065029804c0057010301fa0338067807a⟩, ⟨0x37afb23d3704001d60cc0648304152091046021c0e206e02e014009a0400140080032005,26,0x6d80b4025a04400a2011d01c4051c0540005014000800b4008a02d20414085010201f8040c07e81380164001c067807a⟩, ⟨0x37ae10007583801820a903e81c40d005c02000a0040019,56,0x5400e800c012d012e051002580e20150051c05200050126008000b808a020a043008180fd000e002403d0092013c00580850000011002180b380fa020403f007c809c026c024005d00cf019c051805880c7026204c807f0135026e0268064814b026803fc04e8143⟩, ⟨0x1bab08003ac1b80c105482440f8040,8,0x23c04b00a600ab015c03ec08180fd⟩, ⟨0xdeb84001d60e006082a40e205c02000a0040019,59,0xa801d0018025a025c0a2004b01c4051c05400050140008000b816b011405b0066016a020a040c07e8138000e002403d0092013c00580850000011002180b380fa020403f007c809c026c024005d00cf019c051805880c7026204c807f0135026e0268064814b026803fc04e8143⟩, ⟨0x6f5c2000eb070030415207102e0100040019,71,0x88011803d0180009006600ab0272022803f8014002e0440094813d0056047408d80650004002c0a3812f025c001002b816d0124027800b01050214042c07c80fa01f6040807e0138013804d801300b2000e000004400900174033c06701460162031c098813201fc04d409b809a0192052c0430167013a050c09a00ff01e001e808180fd⟩, ⟨0x37ae10007583801820a90388100040019,14,0xb60089013005b809c009c026c05180430167013a050c09a00ff⟩, ⟨0xdeb83ac1c00cc06082600fa07102e013c082020,30,0x15813b003200140300020002e004c04501050214027009b00070110021809a00ff001200b80000131026403f809a8137013a032404d0143⟩, ⟨0x37afbabd6407042000eb0660304152091046022010e07c03001700a80500278104040005,25,0x7500800038060002402720440094811d0236041807d80fd026c04c807f0135026e00980670086026803fc07780ad⟩, ⟨0xdd5eb2023c10007583a01780b805802a412208f044021c0f806002a00f8050020,15,0x4a408b8139009e010005b00fb01fa04d809a00ff026403f809a8137⟩, ⟨0x6eaf59011e08003e41d60c906082e0152091046021c0f806002a00f8050020,13,0x4c0252043c08700c002e4038c06700b2019e02b807780ad⟩, ⟨0xdeb84001d60e006082e015208c03e01c40d005c02a00a0040019,59,0xd803a001d02660184031005c012801f0004017300ee03740b88106021803b80590007014a00240b78092013c00580850000011002180b380fa020403f007c80900174033c06701460162031c098813201fc04d409b809a0192052c04e80ae01de02b409c009c028604d809a00ff⟩, ⟨0x3820c105c02a4148091046022010e028,9,0xb6018001340880118023a047006700cf⟩, ⟨0x1bab08003e41d60d406603241820b8054829012208c04381f00c0028,25,0xc501e402dc04d80c001e202ac0918111023e04a408c81170092038c07c80fb01fa04d809a00ff019c02c806780ad⟩, ⟨0xdeb84001d60e006082e015208c03e01c40d005c0140080032008,33,0x33003402a00bb00440002005004b01740270027009b00b1018e05180a58007010c059c09a00ff00120000098813201fc04d409b809d019202680a1816f⟩, ⟨0x37ae10007583801820a904c02300e206802e00a0040008,63,0x1d001b0133003a018804a006600b800cc015806400f802a009d801901c003880398177020a043007200e501dc001c05280090124027800b010a0000022004300fa020403f007c809c026c05c00b7802e012002e806780ce028c02c40638131026403f809a8137013403240a5813401fe02740a18167⟩, ⟨0xab03820fd07c83ac1d00c105802a410e028,4,0x9804a408e011b⟩, ⟨0x6eac2000f907583501920b805802a411e08804381f00c0028,16,0x156026c09480f2022e013802780b6016e03ec07e8136026803fc05680e3⟩, ⟨0x6eac2000f907583501920c105c02a412208c04381f00c0028,12,0x9804a4087810e018005e807180ce0164033c05700ad⟩, ⟨0xdeb84001d60e006082e015208c03e01c40da06802e00a0040019,65,0x3a003c02c003a006500d804cc033806d00c401c0038806f00b800cc019007c015005ec04b017401f0043008680ee0270001c052800902de024804f001602140000044008602ce03e808100fc01f2027009b00900174033c06701460162031c098813201fc04d409b809a0192052c09a00ff013a050c0570051⟩, ⟨0x1bd708003ac1c00c105482601180710340170050020,60,0x6601c404a006d005001ac03e00a801c20388039817c0102007c010000502f0041408680e401ca03b800380a50012027800b010a0000022004300fa020403f007c809c026c05c00b7802e012002e806780ce028c02c40638131026403f809a8137013403240a5813401fe02740a18167⟩, ⟨0xdeb84001d60e006082a413008c0388170050020,43,0x1dc0b980dd012c05e40bd80e201500280050817d020c040807e00ae01de02b40b8016f005c024005d00cf019c051805880c7026204c807f0135026e0268064814b013a059c09c009c028604d809a00ff⟩, ⟨0x6c8f4dc2250fb067823010007e83e41d60c905c02c01520a004d023811008702080a0032014,28,0x7000e4074802700d603b40790097017c02f005380480188012807180a901c8039407700f901f404c807f0051023004800910128⟩, ⟨0xdeb83e01d60e006082fc0e206e03401700ac050020808003200c,38,0x3780af0066037004a0039006c007803a001d02660184031009300b8043008680ee027000240000131026403f809a8137013a032404d007c014a00c8054009c028604d809a00ff⟩]
def os : List (Nat × Nat) := [(339,0x6f5f4dc10007803ac19a0c906082a013009204881a009a020), (340,0x1bd7d9183ac0fa071034014009e04d01a80c0048005), (341,0x1bd708003ac1c00cd06081c40a0020), (342,0x37ae100075838019a0c104c01c4098020), (343,0x37afb23d6409c01fa0eb0668324140099048821c0fa0710370130060029), (344,0x36462ac14809c04b00eb06683241320910438130072029), (345,0x55810007803ac1c00d806683241820b805402981320910300130080020), (346,0x37ae100075838019a0c10388130080020), (347,0x1d60e006683241600a004c82440c004c), (348,0x1bd708003ac1c00cd06081c4098020), (349,0xdeb84001d60e006683040e2020), (350,0x4001e20eb0668304124091), (351,0x4001d60e006683241820a90488180098021), (352,0x1bd707583801a00cd05002601220880300130052021), (353,0x4b0100075838019a0c906082641220680300140098040), (354,0xab04b010007c83ac1c00cd06483041700990488180098040), (355,0xdeb84001d60e00668304098040), (356,0x6f5c2000eb070033418204c), (357,0x66e02000eb0700304152091046021c080021), (358,0x1bd7d91e9b82000eb06683241820a804882200d004d00c8050018005), (359,0x37ae100075838019a0c1), (360,0xdebec8f4dc10007583301920c1054824411808703e81c40dc06802e014009a0400140080032005), (361,0xdd584001d60c1054824411808804381f0080028), (362,0x37afb23d3704001d60cc0648304152091046021c0e206e02e014009a0400140080032005), (363,0x37ae10007583801820a903e81c40d005c02000a0040019), (364,0x1bab08003ac1b80c105482440f8040), (365,0xdeb84001d60e006082a40e205c02000a0040019), (366,0x6f5c2000eb070030415207102e0100040019), (367,0x37ae10007583801820a90388100040019), (368,0xdeb83ac1c00cc06082600fa07102e013c082020), (369,0x37afbabd6407042000eb0660304152091046022010e07c03001700a80500278104040005), (370,0xdd5eb2023c10007583a01780b805802a412208f044021c0f806002a00f8050020), (371,0x6eaf59011e08003e41d60c906082e0152091046021c0f806002a00f8050020), (372,0xdeb84001d60e006082e015208c03e01c40d005c02a00a0040019), (373,0x3820c105c02a4148091046022010e028), (374,0x1bab08003e41d60d406603241820b8054829012208c04381f00c0028), (375,0xdeb84001d60e006082e015208c03e01c40d005c0140080032008), (376,0x37ae10007583801820a904c02300e206802e00a0040008), (377,0xab03820fd07c83ac1d00c105802a410e028), (378,0x6eac2000f907583501920b805802a411e08804381f00c0028), (379,0x6eac2000f907583501920c105c02a412208c04381f00c0028), (380,0xdeb84001d60e006082e015208c03e01c40da06802e00a0040019), (381,0x1bd708003ac1c00c105482601180710340170050020), (382,0xdeb84001d60e006082a413008c0388170050020), (383,0x6c8f4dc2250fb067823010007e83e41d60c905c02c01520a004d023811008702080a0032014), (384,0xdeb83e01d60e006082fc0e206e03401700ac050020808003200c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 339 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x28813cc9904b8253125892848923e91788ba44221c90bc84a41e20a904880a3e71f00f1073637c1bc0d4463c30e1830b7855c29b14b09f04f01f00f7077039a1ca0a5852427813b093046820c10307e038c1b80d7069833c18c0c004b825010207c032017406a027 else (if page<2 then 0x489a3fd1ee8eb46ca32517a8a444921910c4836416204101880b404a020fd47d73e79ec8f487a03cb1e24ed275e3961c74e2e70d3841c1ce0470037f1bccd5c68633b9984c9663c31c98d0c4e62630d9860c1e607303180cc045f22e79738b6a5a72c115ccab8514 else 0x6aeb535a80d35698b479a38d126883439a0ccfd67db3c5988c9b64d31bd8dac6b632b175850c22610b0317fabf65f92f19752ba35c4addd688b435a0ac8d612ae1555a9d94d4a55513a879428a0d503280d402a004ffa7a93ce9d54e9a73d38a9bc4dca6952f4922)) else (if page<4 then 0x8fbc7d63e51f18f7c7863b31c08cac54e2a31508a144ae1f50be85ec2be12b08784241fa0f706a834419e06901d7fe3fd1fe0fe87ee3f6defcf717b1bd85e5ef2d7963c99e3eef076ebb35d0ae8373db9d5cc6e17703b79dbc2dcb6e53645b20d8b6c1b5d5aced64 else (if page<5 then 0xb23d91ac8b644ae755e6ab7434a14d0a284f425a10d06282d3fe9fb4fbe7db3de9ee4f6e7b53cf9d74e7670d37e9becdee6e536f9b74db26d53699b44d2a68333f99f4caa6513279934c9663b31c98dcc6a5e32de9564a9650926a92bc91247b21b90bc82a3f91f9 else 0x5d4eea5751ba85d36e99748ba35d06e77734b80dbfadc56cfb38d96ec9d64a))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 57, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 313) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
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
theorem origin5Pg313 : ∀ k : Fin 2, 5424 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 5567 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (313+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 315) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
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
theorem origin6Pg315 : ∀ k : Fin 1, 5567 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 5629 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (315+k.val)-5567) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 316) : 5567 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5567) := by
  have h := origin6Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5567 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-5567) := by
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
theorem origin8Pg316 : ∀ k : Fin 7, 5683 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 5737 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (316+k.val)-5683) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 323) : 5683 ≤ seedRef (i) ∧ seedRef (i) < 5737 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5683) := by
  have h := origin8Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5683 ≤ i) (hi : i < 5737) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-5683) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5683+(i-5683)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-5683) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg323 : ∀ k : Fin 1, 5737 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 5791 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (323+k.val)-5737) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 324) : 5737 ≤ seedRef (i) ∧ seedRef (i) < 5791 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5737) := by
  have h := origin9Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5737 ≤ i) (hi : i < 5791) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-5737) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5737+(i-5737)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-5737) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg324 : ∀ k : Fin 2, 5835 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 5878 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (324+k.val)-5835) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 326) : 5835 ≤ seedRef (i) ∧ seedRef (i) < 5878 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-5835) := by
  have h := origin11Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5835 ≤ i) (hi : i < 5878) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh11) (i-5835) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 5835+(i-5835)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt11 (i-5835) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg326 : ∀ k : Fin 2, 5878 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 5919 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (326+k.val)-5878) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 328) : 5878 ≤ seedRef (i) ∧ seedRef (i) < 5919 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-5878) := by
  have h := origin12Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5878 ≤ i) (hi : i < 5919) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh12) (i-5878) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 5878+(i-5878)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt12 (i-5878) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg328 : ∀ k : Fin 11, 5919 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 5972 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (328+k.val)-5919) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 339) : 5919 ≤ seedRef (i) ∧ seedRef (i) < 5972 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (i)-5919) := by
  have h := origin13Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 5919 ≤ i) (hi : i < 5972) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh13) (i-5919) := by
  simpa only [show 5919+(i-5919)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt13 (i-5919) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5972, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs323 : i < 323
  · by_cases hs315 : i < 315
    · by_cases hs313 : i < 313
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
    · by_cases hs316 : i < 316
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
  · by_cases hs326 : i < 326
    · by_cases hs324 : i < 324
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs328 : i < 328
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
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<46) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<46) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State14]
  by_cases h : i<5972
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5972 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5972) hj
    change Sat f (wantedMask (i-5972))
    rw [q]
    exact outGood f good _ hj
