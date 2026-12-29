import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xcbb0248114004, 0xe005, 0xdeb819409203500a0030010005, 0x1b2307581a00b00500278124010005, 0x34012005, 0x54012005, 0x94012005, 0x2480a4012005, 0x114012005, 0x1ac807803ac1c80e006d83381900c105c02a41400910438130012005, 0x4401a005, 0x9401a005, 0x11401a005, 0x13401a005, 0x4400e2050020804401c005, 0x4400e20490148080022005, 0x4400e20500148080022005, 0x22005002080a4022005, 0x9402a005, 0xd402a005, 0x11402a005, 0x6f5c0b804501e0080034005, 0x1680a404a005, 0x3280d404a005, 0x37ae04d02480d4052005, 0x37ae0cd0268124052005, 0xd9183ac0e20580278124052005, 0x36fba6e09a04041d60c105c8264052005, 0x26812408a005, 0x32812408a005, 0x53019807d0388134092005, 0x37ae07d03c8154092005, 0xa603300e206502e014009a005, 0x24c03601700a004e006, 0x4400600200088038018008, 0x4400e20200088038018008, 0x4400a00300100044018008, 0x37ae0eb07003341820a904c82440fa071028013c0920410100050018008, 0x9402a00d003801800a4048008, 0x5200d00500248118088008, 0x5200d00580248118088008, 0x5200e20670278124088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x9942f014804001e40d006702c0140092008, 0x35380eb0640248120009, 0x40a06a01d00b805800a, 0x1d600b, 0x6f5c0b803b010007c02800c, 0x6f5c0fa05b01d808002800c, 0x6f5c1d60e006d030415209904882300fa071028013c092044020808002800c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x4f807c03600f, 0xc405e00f, 0x93c0be00f, 0x11e00f, 0x4c008003101700b0050010, 0xcbb0240114010, 0x2080c4052011, 0x3880c405a011, 0x3880c405e011, 0x388104062011, 0x288134092011, 0x28813c092011, 0x388144092011, 0x122011, 0x19b806c0304152099048823010e01e, 0xcf02f814009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0xdeb8aa80fe07d01f00ec06401f, 0x3f80fc07601f, 0x1c006082f01700b005001fc07e01f, 0x3f817c09e01f, 0xa0020008203e01e00e0060020, 0x3e01d60a8048810407c020, 0xdeb81f40f20710340194088024, 0x6f5c0ec06e034019c08c026, 0x5480c4052027, 0xc405e027, 0x2f81740b805b82d41600a9053028013209604400d806a028, 0xeb068033c19a0c906082c0152099047021c098028, 0x3820eb06c02e01600a9050026410e028, 0x39e0eb06c02e01600a9050026410e028, 0xab044a0eb06c02e01600a9050026410e028, 0x22507583a01820b0054826410e028, 0x6798150028, 0x4b2028, 0x3880c405a029, 0x3880c405e029, 0x388104062029, 0xbc02000fe0790338160070029, 0x3c8104072029, 0xd9183ac0fa071028013c082029, 0x7482a414a029, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x2d807c036819009802c, 0x1b406202d, 0x3e81b409a02d, 0x3e81c40da02d, 0x1b2307581f40e2068028013c082030, 0xd9183ac0fa079038813c092030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x964072031, 0x9c4072031, 0x60810407e031, 0x162031, 0x5a80e406a033, 0xda03d01780b805a8290128034, 0x22107a03ac1780b805b02d4128034, 0x34dc0ba05a02b8158034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x5a81d4072035, 0x5e00fa0790340160082035, 0xbe03f010007d03881940b8035, 0x3e81e40ea035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3c8104072037, 0x3f810407e037, 0xbc02000f206802b8124082037, 0x3f81e40ee037, 0x364610107e83ac18208003c81600ae038, 0x36460f803e81d80e406a03401900b0038, 0x364617807c03ac10007f03681a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x9c407a039, 0x60810407e039, 0x9940ea039, 0xd37690417403a, 0x3f81ec0b603b, 0x3f81f40f603b, 0xbe03f010007d03a01c409a03c, 0x1f408203d, 0x15509380fa03d, 0xbf03f810007f03d01d809e03e, 0xbf03f810007f03d01b80bc03e, 0xbf03f810007f03d01d80bc03e, 0xbf03f810007f03d01d80dc03e, 0x17e03f, 0xe0030417c0bc05c02c0140040, 0x4e2040, 0x37ae0f80758380150071030014009a041, 0x9c0182041, 0xa401e40ce058028013c092044, 0x18a045, 0x5380dc05e028013c094046, 0x33813c092047, 0x1bc0ce047, 0x18e047, 0xd4e69b4190048, 0x28813c09a049, 0x38814409a049, 0x3c81640aa049, 0x3c81640ae049, 0x1b2307581e40d2049, 0x6681b409a04b, 0x17c0b604b, 0x1ec0b604b, 0xfe83ac1b80d806683201700a9050026410e04c, 0xe603b01b80cd065031011804c, 0x35900eb06803341900c1054824812204c, 0x3980eb068033413604c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0x6b204420eb06a034019004c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0xb801fc0fa07103701a00a004d, 0x1740aa04d, 0x1740b604d, 0x1f40ba04d, 0x3881b40ca04d, 0x93c19a04d, 0x99019a04d, 0xab419a04d, 0xd646a6c19c04e, 0x3f817c0b604f, 0x3f81bc0ce04f, 0x3f81c40de04f, 0x5c010007103701b00d0050, 0x1b230b803ac0fa07903881b80d8050, 0x1e00eb0700338190051, 0x1a2051, 0x1d60e003001680ac054, 0x1af6d63836c0ac054, 0x1d40b2055, 0x1f40ba055, 0x3f81e40ee057, 0x5e010007903b01d00d0058, 0x1b2059, 0x1f40ba05b, 0x3f81f40f605b, 0x6eac1f808003e81e80e805c, 0x3e81ec0ea05d, 0xbf03f810007f03d01d80dc05e, 0x1be05f, 0x758380126060, 0xd916b1c1c0060, 0x6b241c0060, 0x6bdc1c0060, 0x1bd70758380182061, 0x36a5b2307303900cc064, 0xce065, 0x3e81c40da065, 0x1d40da065, 0x3e81e40ea065, 0x3f81c40de067, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x1d606b, 0x3e81ec0ea06d, 0xdbf6c8c1e0070, 0x1d6073, 0x1ea075, 0xd9183e01d6078, 0x7f01fa0f4075833417807c, 0x6eac1f807c, 0x55a07c, 0xab01fa07d, 0x6eac1fc07e, 0x9c01fe07f, 0x202081, 0x6520114086, 0xeb068033c18c0a604b0238110087, 0x4c8244112087, 0x548264112087, 0x648264112087, 0x1c106c02e01600a004c8244114087, 0x11003601820a904c8244118087, 0x1d60d806783341920b8050026411c087, 0x67827c11e087, 0xf107583a01a00b80580264122087, 0x7583781a00cf05802a4122087, 0x6401a00cf05802a4122087, 0x5b826412e087, 0x7381dc0d0067832812e087, 0x6601b00b805a8280132087, 0x5b82a414e087, 0x39c0eb06f034019e087, 0x3300c105a826412c088, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0xe603b01b80d0066832818808c, 0x33412208d, 0x7341a00cd0580280124091, 0x6c034019a0b505802a4132091, 0x6082c4152091, 0x68833c19a091, 0x78834419a091, 0x78834419e091, 0xf883ac1a00cf06082d4132092, 0x2d4132095, 0x304142099, 0x6082e4152099, 0x7781fc0e006f83681ac09e, 0x49e09e, 0x6082fc16e09f, 0x7a01f00e907303901900a8, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x8083c41820b1, 0x4ca0b4, 0x30417a0b5, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x8083fc1820bf, 0x1bd708003ac1c00c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083fc1fa0c1, 0x1c407203501900c5, 0xe203d41900c5, 0x7483641920c5, 0x3641aa0c5, 0x68833c19a0c9, 0x7483641a20c9, 0x1d60cb, 0x78834419e0cd, 0x3f41ba0cd, 0x1ae0d5, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0xab0520266132096049c0fe, 0x37ae111, 0x40a127, 0x37ae129, 0x432131, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x40816d, 0x43016d, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x440191, 0x448191, 0x440199, 0x44a199, 0x44819f, 0x4421b5, 0x4401c1, 0x4481c1, 0x4421c5, 0x4601c5, 0x4421cd, 0x4481cd, 0x4481df, 0x4601e9, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x5582aa0e0030417c0bc05802a4140040, 0x1bd70758380182098, 0xab05202580cc03f81b00b80548280132087, 0xeb06783341900a0048822010e04c, 0x37ae0f90758380182020, 0x6f5c4e00eb07003040fa0710280124076031010003c018008]
def ts : List Step := [⟨0x1bd707583801820710248080022008,75,0x248049808a02b4030002980a10144031806b80d800580348001001301c801cc08c815101c203880af80890228055004a8060007800f80370107006c009002b80230082003c0998139027e0504086010d02240494093012f025204c0095015901ce03e40730116020c056c05180df02bc03380ab815502580028000015202a604ac0ab0158019e03e806680d1⟩, ⟨0xd640ab02900f107582e01600a9050026410e07f03781a00ce0500260124050008,16,0x29a015405600c60132048401580270170027005d0127024002b80aa812c⟩, ⟨0x6f5c4e20f1075838018207903b01b8092031,33,0xc001900288049008400da01b004a813f0282039805180e40230007c0708117022c0564067015702aa04b0000015202a604ac0ab0158019e03e806680d1⟩, ⟨0x37ae0f107583801820a903c819c0a004c02480c4050008,50,0x4900930190056806000530144031801601510228025c0b1016101b004e409f8141026004a807380f901cc0418051810f0262039008c001f01c2045c08b0159019c055c0aa812c000005480a9812b02ac056006780fa019a0344083815b⟩, ⟨0xdeb83ac1c00c105481400980490140080022008,46,0x6480c701900300051002a01ac00740690163004804cc09c8125024c04bc09480e6014600280720118003e038408b80dc02c004b808b0159000005480a9812b02ac056006780fa019a037c0af00ce01a2055c0aa812c⟩, ⟨0x2ac0bf03f81d60e0068033c1900c105802a413208003e81e40ec06002c8150098028,51,0x1100778049012604200488123015602a806600ad019005380a6814601e803dc0a200c10180014c02a805402b8028806301240250048006800e701f205480a9812b02ac033407d0106013c05600720159019c055c08380ae019e05540960058⟩, ⟨0x6f5c1d60e006403041520900338130050020,84,0x2a00a0065009d012200d40740037008c042407980f6026400e003d007b004401f0043808600d802540a88088018a02040b280d801a604900998139027e0504086010d0224036806e813002540398051800a021e04c40720118003e038408b80dc02c004b808b01590000037c0af00ce02ae03a80ad80e701f2016005f80b80080059001680cd013c00e80a90153025605580ac00fa02aa04b006780d1⟩, ⟨0x37560fc04001fc0e805b,4,0x192031c06400e1⟩, ⟨0x5e01f80eb07002000fe07903a01800a8049,11,0x31405100c40180059c0ac80a3019c055c0aa812c⟩, ⟨0x6f5f5900f407883ac1820b0054826412408003f81e40ce04902080d0052011,35,0x1c002f8147021c051008200f50170031802000bf00b8004402e8133027e0554096000001ce03e40a90153025603e80830111020a01c8086815602b004480860107⟩, ⟨0x1bd7075838018204d0248080022008,52,0x13805880138024003800fc0998139014600280a8807300f004c4098012a01b0034806b0168003e00000a90153025605580ac00cf01f40334073013f01c2045c093012f0252049406f815e01c8046006e0160025c04580ac80ce01a2055c0aa812c⟩, ⟨0xdeb83ac1c00c806082a4120020,51,0x5980b4815b021e037806900d6024c04bc0948125012a0544039807802d0007c00000e40230039809f80e102b2037c0af0131022e03700b000ce02ae05540970116026004a80b5002d019a00e80a901530256055807d009e02b0033c068812c⟩, ⟨0x6f5c1d60e00640304120020,51,0x18400b004b004c00ec02e805702d6023404a815100e601e00b4001f01c803840988118022e03700b0002d007404d409c013f025c04c00950159000005480a9812b02ac03e806680e6022c028c04f0158019e037c0af00ce01a2055c0aa812c⟩, ⟨0x37ae0eb07001f40f207103381800a004f02480ec040008,23,0xc4060000c0028028801480030272028c067015702aa04b000f800002a4054c095815602b0033c07d00cd⟩, ⟨0x37ae0eb07003201820a903f81f4098020,63,0x300051003101300010002800802da02240aa006000a0013804d80d801a4035003280bd0176019c06e00b8020402fc0ae80a9015c04e409f010c021a04480928126025c04bc0948106014603a40b6015b01ce03e400f800002a4054c095815601f4033404f0158019e037c0af00ce01a2055c0aa812c⟩, ⟨0x6f5f6460eb04001fc0fa0710340134092005,18,0x3b80d201c601cc06b80b7016c02c0050001e027404f80a00125024c04bc09480b3⟩, ⟨0x3220f407583041700b504c822010e034,8,0x1f003cc0a28071028605080888105⟩, ⟨0x1ac80bf03f81e20eb05802a412208704001fc0fa07603a81b409a041,13,0xf10206033005c0091011e018406d806402aa04b00ab0158⟩, ⟨0x1bd707583801900c105481fc0fa020,68,0x17003c804f80bf006805c40b8009501b002d80a880d200e401cc06b007801bc05a00988118022e03700b7801c016600340b7013a027e0504086010d02240494093012e025e04a4098012a01cc045805180e901ce03e4083815b020005b000f800002a4054c095815601f4033404f0158019e037c0af00ce01a2055c0aa812c⟩, ⟨0x6f5c1d60e0064030415207d0338130040008,54,0x8a015a012a03b001280c6001800500018029027204c009500000146027806f815e020e040008a81310232037008c00e402e4056408b00ce02ae04b805f80a90170057405700e902d804180ad80e701f205480a9812b02ac056006680fa02aa04b006780d1⟩, ⟨0x37ae0eb07003201820a903e819c098020,57,0x15a022803b004a80c6006402600048004000a00200b98139024a04c0095000001be057804f010702000454098811901b80460072017202b204580670157025c03f405f80a90170057405700e902d804180ad80e701f205480a9812b02ac056006680fa02aa04b006780d1⟩, ⟨0x1bd707583801900c105481f4098020,56,0x2a202540398025002e0018009000b009a00740690174017002fc0ae80a9015c0494093012f025204c00950000020c028c04f00df02bc03a40b6015b01ce03e40a90153025605580ac00cf019a03e8098811901b80460072017202b2045806700d102ae0554096012e⟩, ⟨0xdeb83ac1c00c806082a40fa020,38,0x460078011c01cc05a80b6003c05d406e0118023203900b9013a028004b8098012a02b200000a901530256055807d00cd01cc045806f815e019c055c0aa809e02b0033c068812c⟩, ⟨0x37ae0eb070030415207c03c81b40ce04f0260124062010,54,0x6000c201140210042808f00f801f403f0039004204d8017013400a0013c09e813c009c018804d80d801a604fc0a080da005e0004000015202a604ac0ab0158019e03e806680e6014602ec06e0117025c039008c80e1022c056406700d102ae05540960063⟩, ⟨0x7e83ac1b00cd0640304152099048821c0f804c,14,0x8d80a801c005300a500a701da049c0900106020e044c07e8122⟩, ⟨0x37ae0eb07003201820a904881f00f204c,76,0xf20144084811000e603cc07b00af02a201e803d806c00d601fc00d0083018a03180bc00d501a405dc03480bc017602e005f815d015202b8092013e027e04300868112024a04980978129026004a800000e6020c028c04f004201d2039c07c815202a604ac0ab0158019e033407d010702b6040007100e40232037008b80e102b2045806700d102ae0554096012e⟩, ⟨0x7583701a00cd06402d41600a90500264124091,11,0x47408d014b01f803ec07f80fe024a049c09000fd⟩, ⟨0x37afac807e83ac19a0c806082a413209204881fc0f206e036819c0a004d,31,0x10c02500c60134026004d80b8020205e808800a4024402d807e81390276055407380f9020c040000e009e025800000a90153025605580ac00fa⟩, ⟨0xdeb83f819808003f81d80dc05b028013408800c,7,0x32c05280a6006602c809d0141⟩, ⟨0x3ac1c007903001680b2049,3,0x30005080a2⟩, ⟨0x9940ea039,3,0x1d40880073⟩, ⟨0xdeb8ab01fa0f807583801900c105482440ce04d,45,0x15100d805f804100c502fa05f00bd80690178035c06c013e027e04c009500e602b6028c06f80e402320564006801c000005480a9812b02ac03e806680a0013c056006780dc022e045806700d102ae0554096012e⟩, ⟨0x7e83ac19e0cd06402c01520a004c824812204d,5,0x17a0220040409100b6⟩, ⟨0x6f5c1d60e00640304152020,63,0x544044006c018a020006200c002fa02c40590020030002e005d8068017802d0069017f014005e406e00e4022e046407080e202ec040009d013e027e0494093012e025e04a4098012a02b200000a901530256055807d00cd01cc0458083015b014602780ac00cf01be057806700d102ae0554096016c⟩, ⟨0x6c8f4dc17e08083ac1b00c105c026412208703e81e40e205b028013c092029,28,0x12002e405d808b01c8022408a809302a8025008a006001d8025402c805a00dc0178033810c021a044807d0130025405640730106⟩, ⟨0x10107c03c41d60cd06403041700a804c8248122087,10,0xa7810b01f603c0081010f024a049808300fd⟩, ⟨0x1bd707c03ac1c00c806082a012204c,65,0x900114024c044809402a803b0030005a00b601b80318069017802e405d80e40232044c070818202fa031800d00be01b8060c05c015d015c04f80a0810c021a0448097015901cc0418051809e01be03a407380f90036015c09680ce02ae05540960116000005480a9812b02ac056006780fa019a03440ad8137⟩, ⟨0xdd5e9b84c812808083e01e20eb06082a01220790340080010005,16,0x2c0098036806100ba013004a815101c804c408c0117026004a802b812b⟩, ⟨0x37ae0eb0700320182020,41,0x151012a038804b001e014003700c28073003200600c2000700ae06040b600a3013c04d409d012e026004a80ac800002a4054c095815602b0033c07d00cd022c037c0af00ce01a2055c0aa812c⟩, ⟨0x37ae26507583801820b005481fc0fa06801d80a004000c,51,0x31004280c000de030c0238030008a024c085005101e603d803d0074006201e0009811000e604fc086010d022404c0095000001cc045808300df02bc03380ab8155025803ac0c300e701f205480a9812b02ac056006780cd01a203e8083815b⟩, ⟨0x17e07f02000fe07a03c81c40ce03e,3,0x24806b80d8⟩, ⟨0xdeb83ac1c00c105481fc0fa0710280130040011,63,0x148077811e017002ec05e80d401a406200240046021205400c3808b011205500728060012a00f401e003e00dc01a809f0141021804340890125024c04c009500e701f2039808b015b030c02b800500d9025e04a406f815e019c055c0aa812c002000000a90153025605580ac00cf01f403340688133⟩, ⟨0x7041d60cd06483041600a904c821c098028,12,0x158047008f80560298014c0a48148024e04800830107⟩, ⟨0x37afb23d6403ac19a0c905c028013208703e81e40e205002080d4022005,15,0x3b805c0038018c01980070076007c04cc09f8155025803640978129⟩, ⟨0xeb06683241820be05e02c01520990438130080028,4,0x12806280830107⟩]
def os : List (Nat × Nat) := [(352,0x1bd707583801820710248080022008), (353,0xd640ab02900f107582e01600a9050026410e07f03781a00ce0500260124050008), (354,0x6f5c4e20f1075838018207903b01b8092031), (355,0x37ae0f107583801820a903c819c0a004c02480c4050008), (356,0xdeb83ac1c00c105481400980490140080022008), (357,0x2ac0bf03f81d60e0068033c1900c105802a413208003e81e40ec06002c8150098028), (358,0x6f5c1d60e006403041520900338130050020), (359,0x37560fc04001fc0e805b), (360,0x5e01f80eb07002000fe07903a01800a8049), (361,0x6f5f5900f407883ac1820b0054826412408003f81e40ce04902080d0052011), (362,0x1bd7075838018204d0248080022008), (363,0xdeb83ac1c00c806082a4120020), (364,0x6f5c1d60e00640304120020), (365,0x37ae0eb07001f40f207103381800a004f02480ec040008), (366,0x37ae0eb07003201820a903f81f4098020), (367,0x6f5f6460eb04001fc0fa0710340134092005), (368,0x3220f407583041700b504c822010e034), (369,0x1ac80bf03f81e20eb05802a412208704001fc0fa07603a81b409a041), (370,0x1bd707583801900c105481fc0fa020), (371,0x6f5c1d60e0064030415207d0338130040008), (372,0x37ae0eb07003201820a903e819c098020), (373,0x1bd707583801900c105481f4098020), (374,0xdeb83ac1c00c806082a40fa020), (375,0x37ae0eb070030415207c03c81b40ce04f0260124062010), (376,0x7e83ac1b00cd0640304152099048821c0f804c), (377,0x37ae0eb07003201820a904881f00f204c), (378,0x7583701a00cd06402d41600a90500264124091), (379,0x37afac807e83ac19a0c806082a413209204881fc0f206e036819c0a004d), (380,0xdeb83f819808003f81d80dc05b028013408800c), (381,0x3ac1c007903001680b2049), (382,0x9940ea039), (383,0xdeb8ab01fa0f807583801900c105482440ce04d), (384,0x7e83ac19e0cd06402c01520a004c824812204d), (385,0x6f5c1d60e00640304152020), (386,0x6c8f4dc17e08083ac1b00c105c026412208703e81e40e205b028013c092029), (387,0x10107c03c41d60cd06403041700a804c8248122087), (388,0x1bd707c03ac1c00c806082a012204c), (389,0xdd5e9b84c812808083e01e20eb06082a01220790340080010005), (390,0x37ae0eb0700320182020), (391,0x37ae26507583801820b005481fc0fa06801d80a004000c), (392,0x17e07f02000fe07a03c81c40ce03e), (393,0xdeb83ac1c00c105481fc0fa0710280130040011), (394,0x7041d60cd06483041600a904c821c098028), (395,0x37afb23d6403ac19a0c905c028013208703e81e40e205002080d4022005), (396,0xeb06683241820be05e02c01520990438130080028)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 352 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1ad8d606aa3531a80ce465231e18e8c3c60e2b21568a6853029013f09a04a8216109083c41a20b10508043961c50dd86e42da1500a5052428213f08f846c23411408404041ce0d306903441840b905c028813e09e04e026c112087043021410207a03900f8052027 else (if page<2 then 0x4021ff4ff47f43f79f9cfca7bc3da1ea4f3678b3c29de8eea7723a49d10e647273931c68e327183821c08d926c535d1ac4d5e6a134599a8cbe65d3271914c8664031f985cc2c61530a17ecbdc5d02e59710b2c52728513889b44d126312b895849f2498db06bc35c else 0x5412a054aca55528a941494a3e51b28c545ea1750aa84941ea0550027f13f29f14f7a7a53c29d64e326953489a04c926093009764ba25c12b29574a4250928292148f23a91ce8d1454225912a894446221d0f486742ca15509a84041820b904e823411208103e81e)) else (if page<4 then 0x7533a71c80e337103869c06dbb6cdb611ae4d696b03545aa0d4669db4c1a50d25690347da36d0567833859b6cc6657326d932c7f627b119872c1f5feafc979ebc75e1aee176cbb55d7ae8971cb725b82dbd69cb21587ac155e8ae8571ab61572ab754faa6951ea83 else (if page<5 then 0x9984c7662130b975cb925ad2c3954ca7252d28a937c9724b5256924c8ee47123691a48c646122f91748824311ff8de464a3171818b2457627b134896c4b2249121890446620f0fb87d43b61570a5843c1e60e505b80b3eadf42fa07acbd51e16ece765bb25d8eeb8 else 0xa66532a98d4bda5ad21e8e1467a3351968c745fa2bd15687b42c9f6cf7a78d3c59d8ceb67513a79c7cdb26cd3659ad4d6668b33e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 26, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5241 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 346) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg346 : ∀ k : Fin 1, 5241 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 5282 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (346+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 347) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5241) := by
  have h := origin1Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg347 : ∀ k : Fin 5, 5282 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 5325 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (347+k.val)-5282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 352) : 5282 ≤ seedRef (i) ∧ seedRef (i) < 5325 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5282) := by
  have h := origin2Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5282 ≤ i) (hi : i < 5325) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) := by
  simpa only [show 5282+(i-5282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-5282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5325, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs346 : i < 346
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs347 : i < 347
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3]
  by_cases h : i<5325
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5325 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5325) hj
    change Sat f (wantedMask (i-5325))
    rw [q]
    exact outGood f good _ hj
