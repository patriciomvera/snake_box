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
def ws : List Nat := [0xcbb0248114004, 0x6f5c08802400a0030010005, 0xd6407382200eb06803241200870180080010005, 0x148044012005, 0x94012005, 0x114012005, 0x4401a005, 0x13401a005, 0x4400e2050020804401c005, 0x4400a00300148080022005, 0x4400e20500148080022005, 0x22005002080a4022005, 0x4400a004f02080bc022005, 0xd402a005, 0x5300fa071028013402a005, 0x6f5c0b804501e0080034005, 0x1a80a404a005, 0x3280d404a005, 0xdeb81f40a004d01e00c005a005, 0x36460eb06601f40f20710280134060005, 0x6c8c1d608003f81e40e807102680e006a005, 0x32813408a005, 0xa603300e206502e014009a005, 0x4400600200088038018008, 0x4400a00200088038018008, 0x4400e20200088038018008, 0x4400a00300100044018008, 0x9401a00700300148098048008, 0x5480c4052009, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x33701c008f03041780b8058028013c07f02f008003400e, 0x2780bc02200f, 0x2f813c09600f, 0x11e00f, 0xcbb0240114010, 0x353811007583a01b00d006782e011008702400c0040011, 0x1880b4052011, 0x1880bc052011, 0x2080c405a011, 0x3880c405a011, 0x3880c405e011, 0x388104062011, 0x388144062011, 0x28813c09a011, 0x38814409a011, 0x38814409e011, 0x67983300b504f821c050018, 0x132019, 0xec03e01b, 0xfc07601b, 0x16c07601b, 0x1ec07601b, 0x7a01b, 0x13601b, 0x19b806c0304152099048823010e01e, 0x19b80cf037814009a04c823810e01e, 0x4480de058028013e096048823811001e, 0x66e013c01e, 0x49e01e, 0x2ac14809382800fe04001fc0fa07902080c004001f, 0x3f80fc06e01f, 0x3f810407e01f, 0x1c006082f01700b005001fc07e01f, 0xd91e9b81fc0eb03c81c40dc06802f014009a01f, 0x3f817c09e01f, 0x3f817c0ae01f, 0x3f817c0b601f, 0xa0020008203e01e00e0060020, 0x6f5c0e806c0340194088024, 0xdeb81f40f20710340194088024, 0x6f5c0dc06803381640ae026, 0x5480c4052027, 0x1b2307582000f206802c00e006a027, 0x19e60cc82f81740b805b82c012c08804380d806a028, 0x19905f02e81700b705802a414c09604400d806a028, 0xeb068033c19a0c906082c0152099047021c098028, 0xeb06f034019e0cd06483041600a904c821c098028, 0xab03fa0eb0648304152099049024410e028, 0x22507583a01820b0054826410e028, 0xf107583a01a00c1054826410e028, 0xd403a01700a90530290110028, 0x4b2028, 0x3880c405e029, 0x388104062029, 0x3c80e406a029, 0xbc02000fe0790338160070029, 0x2aa12701e4072029, 0x1b2307581e40d2029, 0x7482c4152029, 0x960152029, 0x1a1405702b005c02c, 0xd3702e815c0ac03f80fc06e02c, 0x34dc0eb03f810407e02c, 0x2d807c036819009802c, 0x1b406202d, 0x3881b409a02d, 0x3e81b409a02d, 0x2fc17007f03f41e008003f81f40f2071034019c07c030, 0x1b2307581f40e2068028013c082030, 0x1b2307582000fa071034014009e030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x9c4072031, 0x60810407e031, 0x162031, 0x4ca034, 0x6f5f6460fe07582000f207102f00f806e035, 0xbc01e40e8068033816006e035, 0xbc02000fe07903a01a006e035, 0x364617807582000fe07903881bc06e035, 0x5a81d407a035, 0x1f407a035, 0x6f5c0e805c02c0154088035, 0x3c81d40aa035, 0x3c81d40ca035, 0x3e81e40ea035, 0x7a82d414a035, 0x1a6e0db03d81d60be05c029812c036, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3c8104072037, 0x3f81e40ee037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0xd37690417403a, 0x7a03b, 0x1ec07e03b, 0x3f81ec0b603b, 0x3f81f40f603b, 0xbe03f010007d03a01c409a03c, 0xbe03f010007d03a01b00b803c, 0xbe03f010007d03d01b00b803c, 0x1f408203d, 0x15509380fa03d, 0xbf03f810007f03d01d809e03e, 0xbf03f810007f03b01b80bc03e, 0x17e03f, 0xe0030417c0bc05c02c0140040, 0x4e2040, 0x80830417e041, 0x36817409a045, 0x192049, 0x8540f806002e81680a804c, 0x6b201d60dc06c03541a00cf064826410e04c, 0x1d60de06b03501a00cf066832410e04c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0x1740aa04d, 0x6681b40ba04d, 0x1f40ba04d, 0x3881b40ca04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0x37560fc04001e80e804d, 0x93c19a04d, 0x96419a04d, 0x99019a04d, 0xab419a04d, 0xd646a6c19c04e, 0x3f817c0ae04f, 0x3f817c0b604f, 0x3881bc0ce04f, 0x3f81bc0ce04f, 0x3f81c40de04f, 0x5c010007103701b00d0050, 0x1b230b803ac0fa07903881b80d8050, 0x1a2051, 0x1d60e003001680ac054, 0x1740b2055, 0x1d40b2055, 0x5e010007903b01d00d0058, 0x1b2059, 0xbf03f810007f03d01d80dc05e, 0x1be05f, 0x758380126060, 0x6b1c1fe0e006f835019e060, 0x358e0e006d03581a8060, 0xd916b1c1c0060, 0x6b241c0060, 0x1bd70758380182061, 0x36a5b2307303900cc064, 0xce065, 0x3e81c40da065, 0x1d40da065, 0x3e81e40ea065, 0x3f81c40de067, 0x1dc0de067, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0xdbf6c8c1e0070, 0x1e2071, 0x1ea075, 0xd9183e01d6078, 0x7f01fa0f4075833417807c, 0x6eac1f807c, 0x55a07c, 0xab01fa07d, 0x6eac1fc07e, 0x8083fc1be07f, 0x9641fe07f, 0x9c01fe07f, 0x202081, 0x6520114086, 0xeb068033c18c0a604b0238110087, 0x9601d00d805c02c01520a004c823c110087, 0x648264112087, 0x3ac1b00d006783241700a004c825011c087, 0xeb068033c1920a604f826411c087, 0x1d60d806783341920b8050026411c087, 0x7381d60d0067832411c087, 0x4f824411e087, 0x25c11e087, 0x67827c11e087, 0x29c11e087, 0x7883ac1d00c90580264122087, 0x3ac19e0c90580280122087, 0x3ac1bc0d8068033c1920b80500264124087, 0x66016a0a9050026412c087, 0x4f826412e087, 0x5b826412e087, 0x29c12e087, 0x3e20eb07403601700b00548280132087, 0x5b82a414e087, 0x67832418e087, 0x64019a0c90580280122088, 0x3300c105a826412c088, 0xcbb652412408a, 0x1d608b, 0xe603b01b80d0066832818808c, 0x33412208d, 0x1ba08d, 0x7381dc0de067832818c08e, 0x7341a00cd0580280124091, 0x6c034019a0b505802a4132091, 0x6082c4152091, 0x688334192091, 0x21d07703781a00cf06302e8158092, 0x2d4132095, 0x304142099, 0x6082e4152099, 0x6c8354192099, 0x6c835c192099, 0x6f81fc0bf05d02d815c09e, 0x49e09e, 0x6f836c19e09f, 0x7883a41920a9, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x80830417e0b1, 0x8083c41820b1, 0x9c42020b1, 0x4ca0b4, 0x30417a0b5, 0x1d60bb, 0xab03f80fd07a03ac1b80bc, 0x3f41820bd, 0x8083fc1820bf, 0x1bd708003ac1c00c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083fc1fa0c1, 0x7483641920c5, 0x68833c19a0c9, 0x78834419a0c9, 0x78834419e0c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x3741aa0cd, 0x3f41ba0cd, 0x3ec0fe07c03dc1cc0d6, 0x3dc1be0d7, 0x8002020fe07e03e01e00e0, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0xab0520266132096049c0fe, 0x37ae111, 0x37ae11f, 0x37ae129, 0x37ae141, 0x37ae14d, 0x42816d, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x448191, 0x438199, 0x44a199, 0x45a199, 0x44819f, 0x44a1a9, 0x43a1b7, 0x4621bf, 0x4481c1, 0x4581c1, 0x4621c1, 0x4421cd, 0x4401cf, 0x4481cf, 0x45a1cf, 0x4601cf, 0x43a1f7, 0x4421fd, 0x458201, 0x15509c04c824e, 0x4b224f, 0x55a259, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0xf107583a019e0cc06482c0110087, 0x1bd70758380182098, 0xeb07003241600a004c82440c004c, 0x37ae0f90758380182020, 0x37560fc04001fc0e805b, 0x37ae0eb0700320182020, 0x17e07f02000fe07a03c81c40ce03e, 0xdeb83ac1c00c105481fc0fa0710280130040011, 0x7041d60cd06483041600a904c821c098028, 0x37afb23d6403ac19a0c905c028013208703e81e40e205002080d4022005, 0xeb06683241820be05e02c01520990438130080028]
def ts : List Step := [⟨0xdebec8f59026507583241820be054826410e08003e81e40e20500260080022005,34,0x5900b30184036005e00a6004a02f80348067003a01a0036015a02b2041403b810400da04b4097011a023603d807b80980296048400300c4024604780050127⟩, ⟨0x6f5c1d60e006082a40fa0710280130040011,47,0x13c08780a6004a0198004002d020602400a3815b024a042408680cd02ae00280938124023e053c00000d201d405200a481200298053805b00eb01a204280a88155013002e80620123023c03200a980b9017605340a58121⟩, ⟨0xdeb89941fc0eb070034019e0c105802a40fe07d03880c0040011,64,0x178019402480420008001408c003d002e050c09d00dc004a04d006980e101c6039803d810500e001dc082006d024e04b4097013001fc03fc083011a0236034408500f601aa03dc0a88006000003180620123023c03200a980b9029a052c09080e702aa03480750148029204800a6014e017402d805d80eb⟩, ⟨0x6f5f6479b814809901fc0eb067823c10e08003f81f40f20710180080022005,28,0xca0494020803f0178024002481440008001401e80fb002e03700128127025404b4098011a0236049008f8006018c0310091811e⟩, ⟨0x1bd707f03ac1c00c105802a40fe07d0388130040011,40,0x23003300a18146027e017406c804f02bc057408c800001a403a80a40149024005300a700b601d6034408501510190054c05c814d02aa026006300ae005c0298018815c0296048405d00bb⟩, ⟨0xd3709942f00fe07c03ac1a00cf063030417c0a904c824811008003f81f40f2068,27,0x45c08b007901e8050409b813201d2038c073007b00e001dc082006d01fc03fc083011b023a034807501480292048007580f7⟩, ⟨0xdeb83f81d60e006082a40fe07d0388130040011,52,0x1f802e004b00f901f003ec06c014402bc0580080810302be04640970124023e0000068810a01ec035407b815101300310091811e0190054c05c814d015c00b807380a6006205700a5812102aa03480750148029204800a6014e017402d805d80eb⟩, ⟨0x6f5c1d60e006082a40fe07d0388130040011,28,0xba014008180cf019c03400b080d201d405200a481200298053805b00eb021405440aa8098015c0298018815c0296048405d00bb⟩, ⟨0x1ac807583541a00cf064826410e04c,6,0x4a811401f002600a58121⟩, ⟨0x37ae0eb070030415207d0388130040011,32,0x1f2025807000b702c603340b100a6006202b80ae014f0172053406900ea02900524090014c029c02d807580f602aa03dc0a88098017402ec0a58121⟩, ⟨0x1bd707583801820a903e8130040011,52,0x178030002c807f00b402cc0a280e500b601740800053019a03f4088010c020403140b2012e0234046c0910123023c049008f814f01a403a80a40149024005300a700b601d6034408500f60190054c05c814d02aa03dc0a88098017402ec0a58121⟩, ⟨0xdebe9b81d60cf06683241820bc05802a413208703f81c40a004c014008002200c,25,0x14a0104017801a002c0056008801e801d016a03700128050009e043c093812801fc03fc0830149024003d807b8158⟩, ⟨0xdebe9bb3700fe06082fc15808003f81f00f207103681a00ce0600278130076035016008002800c,21,0x6f00f402c003a803d01280078022012c010a00dc046806102ac030c05e812e026002ac0470083⟩, ⟨0x37afb23d640a401fc0eb06483041600a904c821c10007c03c81c40c00500260080022005,52,0x1f6026403d007c00e002fc05e0167001a01b4041014702940568048005e005800b40310069015802ac053016600aa0028093812d025c03f807f81060234046c092011f029204800a6014e0130052c09080060196042006500cd029e0310091811e⟩, ⟨0x37afb23d370a404ca24e08083ac1820b00548298132096044021c0f807902f013007c028,26,0x488090009c026403d807c01c201b8082006d01fc03fc0830124023e034407b00f701960434062810b0194053c0910055⟩, ⟨0x1bd7d91e9b8520101075834019e0cd06483041600a904c821c0f807902600c0050020,37,0x7d008e01f00480126028e05a401c0042004400f407d80b501ba036c06e002500a0013c0ac0055025004a8092011f0292048006880f601aa03dc0658108019a0434065014f⟩, ⟨0x6f5f647ac814804041d60c906082c0152099048021c0f80790300130040005,48,0x18e01fc06480b30284036009e802500b4000800c8145000601740b500a6006200b80570168024e04b8092011f01a203d807b809802960484003002602900524090014c029c03ac084010d0188031408580ca029e0488091811e⟩, ⟨0x1bd7d91eb2055829013803ac1920a904c821c10007f03c81c40a004c0180080022005,34,0x6b80fb01cc0264087807b00f8029803880ab004a0154034801d0014049c096812e01fc03fc083014c029c02600a58121000c0310091811e00da051c092011f⟩, ⟨0x1fa0eb068033c19a0c905e02e016a0a9050026411c08703e013006a028,19,0x150072010e00f0038404b80c9026c04cc09e0142027c04f406c80d60238044806a80f5⟩, ⟨0x1bd7d91e6e052027007f03ac1a00cf06683241820a904c824810007c03c81c4098028,39,0x23405a8071008001f807a007c02640264074803d01f6036c06e016d00aa04b809800fe020c047407b00d501ee042006500cd029e01b408201470196049008f80e701a403a80a400eb⟩, ⟨0xdeb83ac1c00c10548240098020,62,0x2600b30036009c02c001000b8000c0b700a6006202b80b6006d028e040c036016b01880314066810b021a03280658165004c046409381290244048c08f0124023e053c00000d1021403200a980b9029a024c06a815501a403a80a40149024005300a700b601d603dc0a88098017402ec0a58121⟩, ⟨0x6f5c1d60e006082a4098020,7,0x548079016f017603d80a88155⟩, ⟨0x15505f019a08003e81e40e204d,8,0x10e01dc04580cc00da028805280a4⟩, ⟨0x1bd7d91e9b82020eb06081f40f20710268080022005,36,0x6e00780448083021a0208066814a0182017805e002c00560058056800e002600c0095812d01fc03fc083011a0236048c08f014f000e0274050017101a2049008f812f⟩, ⟨0x37afb2307583300fa079038813c09a005,13,0xbc01520058056809a025604b408d011b0246047804e80a0⟩, ⟨0xdebec8f59010107583241820a9050021c0fa0790388134040005,19,0x29806f80f202e600980b90171025e03ac092011f029604840a40149024005300a700d1⟩, ⟨0x19e60e783f81d60c105e02d41600a904c821c080028,15,0x3e8071808f0064038409d81380266050009f00ff020c00cc07b00f7⟩, ⟨0x6f5f647a6e07f03ac19a08003c81c40dc04d010005002200c,28,0x2ac00dc01a801e010602080a500bc00bc00b004e009e00c601a4056012d026003f807f81060234046c0620123023c03340a78030⟩, ⟨0xdeb81e40e2068032813406a005,5,0x760090004404f0015⟩, ⟨0x1bd7d91e9b81fc0fd07583341920c1054826412408003c81c409a020,41,0x52021c04c407600f101e003a007980ed01e400980bb00c1017805dc006805d020801b408a80a30148046808d811c022403d806a80d201d4001c00001480292048007580c402460478066814f⟩, ⟨0xbf03f810007f03b01b80bc03b,3,0x21005a008d⟩, ⟨0x6f5c4ca0eb070033c1820b005481c4040011,73,0x9b015e011800f8045007a037007780b502f202080a5017500bc00b0016806300d202b006180c1017805dc006810400da04b409800fe01fe041808d011b023a044806880070188048c08f0108019a043406501740190054c07b01510214053c05c814d02960484005003002e0000009380e702aa03480750148029204800a6014e017402d805d80eb⟩, ⟨0x364617007582000fe071034014009a030,9,0xbc0182027803480680234046c091811e⟩, ⟨0x37ae2ac13809601fc0eb070033018207903b01c409e03b,30,0x38007c00ea044c057803e0150029c022017901560464097013001a204280620123023c03340a780b9017605340a5812100da051c092011f⟩, ⟨0xdeb83ac1c00c105481c4040011,63,0x2980bd006c02f8030c05e0177010401b40a5014700bc0240016002b005a05ec02a800a0060049c09680fe01fe041808d011b0248047c0620123023c032c0668178021a03280ba00f601a403a8000014802920480075814f02e00554064015302a20344085014c029c02e805c814d0296048405b00bb⟩, ⟨0xcf302d41600a004c824411008703f817c09e028,10,0x99803c0064038806d003d008802d40a48033⟩, ⟨0x1b23d3709942fc0fe07582e01600a004c824411008704001e40ec0710278134058028,25,0x7b009a00c8071005f011c00f4046804302fc03f807f81060292048001980c40246047804d00ab019a053c0368104⟩, ⟨0xdeb89941d60e006082a40e2020,78,0x1b0082015e003c049014a009401c8058800100bc016400a001c00ac012c02c001002fe0034082006d025c04c007f00ff020c035407b800702f6018c06180bc013c02b0055812d01a2026805300df01e400980be80c40236048c08f011a019a0434065017402e00554064015301ec054406900ea000005200a481200298053807580b6017404280a780b9017605340a58121⟩, ⟨0x6f5c1d60e006082a40e2020,69,0x3a01dc011008380b3018e02340288080010201ac02b806a0120051c0c000c301780278056017b0156026805300df01e400980be80cd021a042006500cb02e80310096812e0260046808d8123023c049008f814f000003480750148029204800a6014e017402d807580d1021403d80a880c802a602e405d814d029604840aa8170⟩, ⟨0x1e20eb06783241820b0054826410e04d,7,0x174051805302a0044406a80fd⟩, ⟨0xdeb89941d60e006082a4050020,92,0x16601d006a00af0076029c02200b5011a00140470018011e008c006005e018602a80a500bc0104027c0320086007202200aa00a1003c041403b8073001a04100368127025e04c007f00ff020c046808d8123023c034407b00c802a6035407b800700000334086009d0194042c0a7802f014c060801300de02e0015409c813500a403f40aa8102018a060405c814d02960484091010a01a403a80a40149024005300a700ba016c02ec0758151⟩, ⟨0x1bd7d3703f81d60cc04001fc0fa076037013c09a0410180080022005,15,0x90010008d000a018000e801a0024049c0958130000e0274017808a⟩, ⟨0x1bd7d3703f81d60cc06082000fe07d03c819c09e04d0208080022005,17,0x820294021802f008c005401ac0c200c3015404c007f00ff020c00300178127⟩, ⟨0x6f5c1d60e006082a4050020,58,0x10809f002a02f00c28090028e060c08800530256046808d8123023c049008f80d10190054c0038000024a0334086009d0194042c0a7802f014c060801300de01fa034807500b6020403140c080b9029a052c0908122021405540a88148029204800a6014e017402ec0758170⟩, ⟨0x37ae0eb0700304152020,60,0x10c02840410077029401b402f0144012000a001481450016002402e8186005e02980c1002601bc033406500fd0218042c08100c5030205c009380fe01fe04180910124023e053c00000d201d405200a481200298053805d00b601d6034408501510190054c05c80bb029a052c0908155⟩]
def os : List (Nat × Nat) := [(347,0xdebec8f59026507583241820be054826410e08003e81e40e20500260080022005), (348,0x6f5c1d60e006082a40fa0710280130040011), (349,0xdeb89941fc0eb070034019e0c105802a40fe07d03880c0040011), (350,0x6f5f6479b814809901fc0eb067823c10e08003f81f40f20710180080022005), (351,0x1bd707f03ac1c00c105802a40fe07d0388130040011), (352,0xd3709942f00fe07c03ac1a00cf063030417c0a904c824811008003f81f40f2068), (353,0xdeb83f81d60e006082a40fe07d0388130040011), (354,0x6f5c1d60e006082a40fe07d0388130040011), (355,0x1ac807583541a00cf064826410e04c), (356,0x37ae0eb070030415207d0388130040011), (357,0x1bd707583801820a903e8130040011), (358,0xdebe9b81d60cf06683241820bc05802a413208703f81c40a004c014008002200c), (359,0xdebe9bb3700fe06082fc15808003f81f00f207103681a00ce0600278130076035016008002800c), (360,0x37afb23d640a401fc0eb06483041600a904c821c10007c03c81c40c00500260080022005), (361,0x37afb23d370a404ca24e08083ac1820b00548298132096044021c0f807902f013007c028), (362,0x1bd7d91e9b8520101075834019e0cd06483041600a904c821c0f807902600c0050020), (363,0x6f5f647ac814804041d60c906082c0152099048021c0f80790300130040005), (364,0x1bd7d91eb2055829013803ac1920a904c821c10007f03c81c40a004c0180080022005), (365,0x1fa0eb068033c19a0c905e02e016a0a9050026411c08703e013006a028), (366,0x1bd7d91e6e052027007f03ac1a00cf06683241820a904c824810007c03c81c4098028), (367,0xdeb83ac1c00c10548240098020), (368,0x6f5c1d60e006082a4098020), (369,0x15505f019a08003e81e40e204d), (370,0x1bd7d91e9b82020eb06081f40f20710268080022005), (371,0x37afb2307583300fa079038813c09a005), (372,0xdebec8f59010107583241820a9050021c0fa0790388134040005), (373,0x19e60e783f81d60c105e02d41600a904c821c080028), (374,0x6f5f647a6e07f03ac19a08003c81c40dc04d010005002200c), (375,0xdeb81e40e2068032813406a005), (376,0x1bd7d91e9b81fc0fd07583341920c1054826412408003c81c409a020), (377,0xbf03f810007f03b01b80bc03b), (378,0x6f5c4ca0eb070033c1820b005481c4040011), (379,0x364617007582000fe071034014009a030), (380,0x37ae2ac13809601fc0eb070033018207903b01c409e03b), (381,0xdeb83ac1c00c105481c4040011), (382,0xcf302d41600a004c824411008703f817c09e028), (383,0x1b23d3709942fc0fe07582e01600a004c824411008704001e40ec0710278134058028), (384,0xdeb89941d60e006082a40e2020), (385,0x6f5c1d60e006082a40e2020), (386,0x1e20eb06783241820b0054826410e04d), (387,0xdeb89941d60e006082a4050020), (388,0x1bd7d3703f81d60cc04001fc0fa076037013c09a0410180080022005), (389,0x1bd7d3703f81d60cc06082000fe07d03c819c09e04d0208080022005), (390,0x6f5c1d60e006082a4050020), (391,0x37ae0eb0700304152020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 347 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x25912b895849c24a124c90447923c11dc8ec46e22d903c6ca3621b00d646b03551a98d4869c34d1a28ce463c31717c8b7c5642ad1480a305042430fd87143761ba0dc8540286139099849421010307383501a40c406102e416c0a204f826c10e08503e019406a027 else (if page<2 then 0x4112010fe87ef3f39f94fc47ca3de1edcf627ab3d39e98f1a78b3c51e24f0a7443991c9ce327183869c08dfa6c53621ae8d626af3569a84d2469033f1994cba6563271914c8062a30c185cc205fc2fd97bcbda5d82e59714b2c59528513a09c84e226f13689a84ce else 0x5db2ed575eba25c72dc16deb6c5b4ad39642b0f56c2ae5534a98541aa094aca55528a94149ea4a52428f946ca3151828bd436a1950c285d42aa14507a8094009fc4f8a7393969b34caa4e123a8e7468a2a112488c443a1e90e6870433a1650aa851427a13504e823)) else (if page<4 then 0x839416e072fb37d0be61ed6f6a7acbd51e16ed87613ae1d4ce9c72eb941c80e3370d380db76dad6ca3611ae0d656b0357dab4d546a63521a78d3b69c34d1a64d30697b4b9a40d09682b3c19c2cdb66c334198ccae64db2658fec4f62330a983ebcf5e3af15786bb8 else (if page<5 then 0x9e74f327973c59d5ceaa7513a59ca4dfa6d93689b34d926b534599f4cc263b30f9724b0e52d283937c9724b5256924c8ee46d234918c8c245f22e91048623ff1fe8e8472a32518f8c4c6062c315f8aec4d2249121890446620f0fa87b43b61570a584a421e10b079 else 0x53e69f14f7a7b53d69e74d4a65530e96b480a38519e8cd465a31d17e8af455a1ed0ea85d42ca14506680d3cf))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 16, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5241 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 336) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg336 : ∀ k : Fin 1, 5241 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 5282 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (336+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 337) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5241) := by
  have h := origin1Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg337 : ∀ k : Fin 3, 5282 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 5325 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (337+k.val)-5282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 340) : 5282 ≤ seedRef (i) ∧ seedRef (i) < 5325 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5282) := by
  have h := origin2Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5282 ≤ i) (hi : i < 5325) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5282+(i-5282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-5282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg340 : ∀ k : Fin 7, 5325 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 5370 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (340+k.val)-5325) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 347) : 5325 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5325) := by
  have h := origin3Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5325 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-5325) := by
  simpa only [show 5325+(i-5325)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-5325) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5370, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs337 : i < 337
  · by_cases hs336 : i < 336
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs340 : i < 340
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4]
  by_cases h : i<5370
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5370 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5370) hj
    change Sat f (wantedMask (i-5370))
    rw [q]
    exact outGood f good _ hj
