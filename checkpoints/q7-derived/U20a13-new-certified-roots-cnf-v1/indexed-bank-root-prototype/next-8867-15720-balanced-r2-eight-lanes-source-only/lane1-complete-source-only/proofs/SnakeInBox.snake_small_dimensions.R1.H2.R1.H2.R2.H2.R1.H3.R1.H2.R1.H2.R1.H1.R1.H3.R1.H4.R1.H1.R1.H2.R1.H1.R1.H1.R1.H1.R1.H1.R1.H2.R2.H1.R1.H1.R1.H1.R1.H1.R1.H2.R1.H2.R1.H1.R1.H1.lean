import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xcbb0248114004, 0x6520114004, 0x148044012005, 0x4401a005, 0xb401a005, 0x13401a005, 0x33740a100f0060020005, 0x26005, 0xd402a005, 0x1a80a404a005, 0x1a80b404a005, 0x37ae04d02480d4052005, 0xa401a00b00500268124052005, 0xdebeb235362ac1550a404e02661270330092005, 0x4400600200088038018008, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x9402a00d003801800a4048008, 0x32ec0920480228092009, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0xdeb8aa80b803b010007c02800c, 0xdeb81f40b603c010007c02800c, 0x6f5c0d803c01800b404800c, 0x4200d, 0x27807c02200f, 0x1f807c03600f, 0x32f19490490240024010, 0x19760490240024010, 0xcbb0240114010, 0x8403e011, 0x184042011, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x388104062011, 0xcbb6524124012, 0x32ec013, 0x6c93592013, 0x9a01d007803801a80c8048014, 0x42015, 0x33d019805a828013c09604400a003c018, 0xcf3066016a0a004b021c050018, 0x19e605c82d4050018, 0x132019, 0x2f80fc03e01b, 0xfc07601b, 0x13601b, 0xcdd65dc13c01e, 0x66e013c01e, 0x10404201f, 0x18404201f, 0x2080fc05e01f, 0x6eac5540fc05a82000fe05c01e00ec06a01f, 0x2080fc06e01f, 0x2080fc07601f, 0xa0030010004101e00e005e020, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0x2aa127050018008003c810407c020, 0xb0038010006102f01700b0020, 0x7a021, 0x608204082021, 0x19ba04f0260082021, 0xba021, 0x7082040c2021, 0x142021, 0x2f81740b805b82d41600a9053028013209604400d806a028, 0x19905f02e81700b705802a414c09604400d806a028, 0x33cc22507883601a00c905a82c010e028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x2080c405a029, 0x3c80e406a029, 0x1b2307581e40d2029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0x38810406202d, 0x162031, 0x166033, 0x4ca034, 0x3c80e406e035, 0x3c8104072035, 0x10407a035, 0x1f407a035, 0x3e81e40ea035, 0x7a82e416a035, 0xcf383ac16c036, 0xd21685416c036, 0x4ce036, 0x2080fc076037, 0x364617807c03ac10007f03681a00b0038, 0x5e00f207603a01a00b0038, 0x5e010007903b01d00d0038, 0xd37690417403a, 0xd65690c17403a, 0x6c9359217e0be03f81f80e004001fc0fa07902e016407c03c, 0xbe03f010007d03a01b00b803c, 0x17e03f, 0x2000c105e02d41600a004c8258110040, 0xe004001820b50548280122040, 0x1b230758300126040, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0x2000ff07d03d81dc0c105b82d4140040, 0xe004001820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081e40c2041, 0x4081e40e2041, 0x4081f40f2041, 0x34de0eb07083440e0048, 0xd4e69b4190048, 0xd6569bc190048, 0x1b2307581e40d2049, 0x6a742000eb07082440f804c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0xeb068817409e04d, 0x1740aa04d, 0x1740b604d, 0x6681b40ba04d, 0x3e81b40ca04d, 0xd4e87381fe0eb070824410e04e, 0xd646a6c19c04e, 0xd656a7419c04e, 0x1a2051, 0x1d60e003001680ac054, 0x5e010007903b01d00d0058, 0x1b2059, 0x1550a404e026612c09380c205d, 0x1ba05d, 0x35920eb06882440e0060, 0x1bab08003ac1c20d806802800f8060, 0x6b242000ff07b03ac1ac0d406802800fc060, 0x2000f107583841b00d0058024410e060, 0x758380126060, 0xf004001c20dc06b8340140060, 0xd6487802000dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x1ac707e83741ac060, 0x6b241c0060, 0x522060, 0x4081e40e2061, 0x4081f40f2061, 0x36a5b2307303900cc064, 0x3f81e40ee067, 0x1d2069, 0xd9184001d60e106802c00f8070, 0x6c8c3e01000758340160070, 0xd9183c01d6070, 0x4081f40f2071, 0x4081fc0f2071, 0x1e2071, 0x4081f40f2075, 0x1ee077, 0xd9183e01d6078, 0x4081fc0fa079, 0x6eaf5921fc08003ac1ac07c, 0x6eac3f810007d03b01b807c, 0x9603f810007e83ac1c207c, 0x6eac1f807c, 0x55a07c, 0x7f82000ff07b03ac1bc07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x202081, 0x10e8248114086, 0x1108248114086, 0x6520114086, 0x4c8244112087, 0x548264112087, 0x25c11e087, 0xab055429013809603200d004c825c122087, 0x7c41a00b80580264122087, 0xf107583a01a00c90580264122087, 0x126087, 0x6601b00b80500264128087, 0x66016a0a9050026412c087, 0x5b826412e087, 0x6b826412e087, 0x3300d805b82a4132087, 0x5b82a414e087, 0x67832418e087, 0x6401600a00488238118088, 0x3200d0058024411c088, 0x6401a00cd0580280122088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x3300d805c026412c088, 0x6c8324132089, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0x8c41b80bc050026812808c, 0x22906602b012008d, 0x6882c412208d, 0x33412208d, 0x1ba08d, 0x6c01e00b105702b0150090, 0x7f42000f10758340180090, 0x6601700a904c8258128091, 0x6082c4152091, 0x7882c4152091, 0x788304162091, 0x788344192091, 0x78834419a091, 0x78834419e091, 0x7883841a2091, 0x4620da05d0278136092, 0x21d07f83781a00cf06302e8158092, 0x43a0f206d03581a8092, 0x12e093, 0x1aa093, 0x1ae093, 0x679c1d6093, 0x3290093, 0x6c93592093, 0xda03d01780b805a82c8148094, 0x2d4132095, 0x384142099, 0x27012702e4152099, 0x5c82dc16a099, 0x2701270304172099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x37c1b609b, 0x49e09e, 0xd203ac1500a5, 0x7a01f00e907303901900a8, 0x4b20a8, 0x7883041620a9, 0x1d60ad, 0x1d60af, 0x7c01e20eb07083401820b0, 0x7c01e20ee07603a01a00b0, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0x4ca0b4, 0x6082e416e0b5, 0x30417a0b5, 0x3f417a0b5, 0x7e83d41aa0b5, 0x3ec0f807b83981ac0b6, 0x4ce0b6, 0x7f830417e0b7, 0x7f83dc1ae0b7, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x1560aa81fa0bd, 0x4e20c0, 0x8083f41e20c1, 0x8083fc1e20c1, 0x7601f00e006c83581a80c8, 0x7883a41a20c9, 0x7083641aa0c9, 0x1560aa8520270133096049c0cc, 0x78834419e0cd, 0x7883841a20cd, 0x7883841a20cf, 0x7f83841be0cf, 0x7c02000f107703b01d00d0, 0x70837c1b20d1, 0x8083c41d20d1, 0xd6483681ac0d4, 0x3e80fc07c03d41c80d4, 0x3841ba0d5, 0x7f83841be0d7, 0x3841ba0db, 0x7f83841be0db, 0x3f41c20dd, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x4421a5, 0x4521a9, 0x4521b1, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x43a1cf, 0x44a1d9, 0x4381e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x44a1e9, 0x4401f1, 0x4481f1, 0x4521f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x15509c04c824e, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x3591a6d066032008a005, 0x34d80eb, 0xa0030010004101e00e006e01f, 0x11883701980bc0560280126090, 0x4400a00410148080022005, 0x1560aa84e026612c09381fa0dd, 0x67a01500920480124012005, 0x1e007f83f41c20de06e0340140060, 0x3538110075832013c092048014009e020, 0x4400a004f024807c022005, 0x6d4b5920e607201a00b40580280124010005, 0x1ac903c81680b2049, 0x1ac907803ac1c20df06d83201820a9, 0x1d60e0034015c0a004d0248048022005, 0xab4298081028013408800c, 0x1b230c884001f00eb0680320122070, 0xeb0700278130021, 0xeb0700278082021, 0xd9183ac10007903401600a004f02480e006a005, 0xdd587f01d60e106082040f2071, 0xdd587f01d60e105e01e40ea035, 0xcdc0278130021, 0x1b23cdc83ac1c20b505001e40d2040, 0xeb04f0260120021, 0x6c8c1f00eb04f0260100021, 0xd91e9bc1d60e106c030414009103e01e40e2060, 0x1b23d3783ac1c20d104881e40e2005, 0x3647a6f12707f41d60e1050026412207c03c81c40c0005, 0x8b43300dc05e02e01620a004c8250126091, 0x19b804f0240114021, 0x33cc1980bc02e016a0a004c825812208003c81d00d0035, 0xd20679855829013809381e20eb06802e0140099048821c0f2039, 0x66e813c0920480104042012, 0x2000f106082d41520a004c825810e040, 0x6c8c1f00eb0708278100021, 0x67a33722650db06a01ec0c105c02dc12c091044021c06c028, 0x1d60e005b027806c021, 0x7041b00b8050026412808a, 0xd9183e01d60c104f02000e2021, 0xeb070030013c021, 0x6eac2000f1075838013c09904001e40c2021, 0xbc02000fe07903a01a006e035]
def ts : List Step := [⟨0xd9183e01d609e04001a00c2021,69,0x1860142012c042805d00c40190034013e026c04e40998132025e030405c818703180480095812d0086038407280f801ec03480af015c023c02c0057802501ba05600190026003c00c401a0159023e008006300ab0208018c02b805202aa01b80ba0122023a03ac020812c02c400f80538103031605ec051009c031206280c28160⟩, ⟨0x6c8c1f00eb04f02000c2021,29,0xb501a601d003a8099031a02bc01280d2023c037400f002602b000c40190020006803180af812002b2047c051017b013806240c50185⟩, ⟨0x3647a9c07883ac160099048821c0f2069,6,0x5a80d300e601d404c8164⟩, ⟨0x7883ac1d00c90580264122087,2,0x5a80d3⟩, ⟨0xf107583a01a00b80580264122087,4,0x1e602d008d011b⟩, ⟨0x1bab1550a404e025812704041e20cc06082000f2068,13,0x18c00b6015c08400ab014e048c0820103025605880290155⟩, ⟨0x1babd640a4049c0f107583a01820a004c824410e08003c81a0080005,27,0x52809e80f500d20648024800c00ee03500c880730320046808d815b02c8058802900e501f003d80aa806e024404740af00d2⟩, ⟨0x1b23d6403c41d60e0068827813208704001e4042005,41,0x5302ea061c04300b903100194034808100e6043c06a80d30106056c0b2005201c2039407c00f602aa01b8091011d0160064c0c780d20300056008f015c02bc03180c50174022e010c0758160⟩, ⟨0x36460f80758278100021,73,0x77018001fc0970097026402600c0805f017206080c380600318018c01b00570156029c09181040206026c05a0194031e02c005780d2004a00040130180006405580ac011e02b80578049808d031c02700c480e5031403d8029015500dc05d008b818502f603fc06301180232048808e815b02c8058409080a2025604b00b1016001d6010c01f0041⟩, ⟨0x1b2312703ac1820b0050026412208704081e408000c,43,0x380b8816300e601dc0af00d30112027004a009d012c029406580cc010602f805f80fc016402e403280b00234056c0b2012902c405800a7813b025c04f403480f801ec0554091011d015803940370000⟩, ⟨0x6c8f5921fe0fe07d83e01e807c03c41d60d906082d41600a004c821c102040,22,0x54810e0156024c0518096014803ec05d00b9030803b408300f501e8046008c811a0236058005100ac⟩, ⟨0x1b2307c03ac1820b004f026410e021,39,0x24c0bb00950138065c0af015c023c05600c0019602c0028800c818801c203180a7813b029a055009d01470278052809e806901f003d80aa8122023a02b002180e500dc03ac01f8195⟩, ⟨0xd9183e01d60c10580278132021,46,0x7a809c01da05d80678105030003100ac006501ba037006d80da015c06600a50147028204c40a78188027a04f009d8069018c046008c811a023605800510043015803e007280e101ec0554037003f032a048808e80eb⟩, ⟨0x19490758278120021,16,0x38009c00f815e00620570062811e01ba05600c000c60240055c0ac811f⟩, ⟨0xdd5e79c1d60c104302040f2071,10,0x49817602bc05380ae00ad023c03740630095⟩, ⟨0x36460eb06082c413c09904302040f2021,36,0x2fe04c40a9015002ec024804680dc004a00980ab01580336029c04e8095013803480cd00af018c05740ad816402c0010c07c00e501c203d80aa806e007e048808e80eb⟩, ⟨0xab04e02580fe84001fe0fd07c03ac1780b8058828013c099048821c0fc060,33,0xd701d4032005480ca012403ec05980ba01720304097013102a805340a9815102a0053807f811902ba056c0b200e101ec0554091011d01d602d804a00b0⟩, ⟨0x6eac2000f807583041620a004f026412208703f01f00c0040,25,0xfe00d403f00b40092014a067407700d00234046c0ae815b02c803e007b015502440474072806e01d602ac05400a7⟩, ⟨0xd9183e01e00eb0608278132021,54,0x5500fb02de03f407300e901d001ac06680b7027e04dc0988154029a054c0a88150029c05d8049815e02b804780ac0180033c02ac04e8095013c027007800f1018c046408d8160008602b007c00e501c203d80aa806e007e048808e80eb033806640ca80a2⟩, ⟨0x6c8c1f00eb0608278132021,73,0x111022c0448070008f01d801440a1814c027004d401401310260028005b808a01cc01c80498034006201d000e815e02d2000c0ae0012023c0028025804c02b0011c0c000ef01a4027c0cf8008000002d80ce00500332038407280c60230057c0900159023e0288092812602c40580021803e005202b002900f801ec0554037003f032a048808e80eb⟩, ⟨0x1b23d6489382000eb070830414009204881c00c0040,29,0x108024603f008000ee01ee016006580cc00cc01a4063813f029e052c0a400f201a4022404e011a00a403e007b015500dc048808e8094⟩, ⟨0xd91e9bc43a1e008003fc1d60e106e0364140092048821c0f2071034018009a029,20,0xe8041c00680d900f404540400091011c05f4000011c02be0480094016202c005700430140⟩, ⟨0x36460f8075830413c021,42,0xcd81a2008e019809f8145022c054c0a9014e00ec029c055817c02ec027404f01a102bc057008f00dd02b005e4021017a02f005cc0d000f602aa01b801f811f024404740b000a201d6010c0560195⟩, ⟨0xd9183ac18009e04081e40e2021,26,0xbf0001014a06000bc0156022c0560053806c00ce01b404e807001e0031808d011d02be04800b000eb008602b0021018a⟩, ⟨0xd6487f42000f807883ac1c20dc0500264122060,17,0xe601da0344047810d01e805140a5014702a405440a801180232046808d80d6⟩, ⟨0x1ac90bc04001fe0eb07083641a80d005002640fc07903a01a00c0038,5,0xa1011601780740086⟩, ⟨0x6b242000dc06c03401700a004c825010e060,4,0x28c04d004780b7⟩, ⟨0x6c8f4df9e60fe04001fa0f107583841b80b5050026412208703f01e40c0035,36,0x1a203d0024014a0096051002f007502d4028403a01150116039807480e8010c069c07d0058020005dc07c811a023604740af81200256058806b00e102bc05700558160⟩, ⟨0xd91e9bf3cc27008003e01d60e106e036416a0a004c824410e07e03a01c00c0035,37,0xb300560124098804b0286017803a8091014205c803a01150116039807480e801ce0218091011d02be048009581620128035801680ab02c0048c0d401a502bc057004e00a2⟩, ⟨0x1b23d37e7984e00f807583841b80b5050026412208704081c00c0035,30,0x6100b3025c04c4077014402860344047808c0352048c05001a8014602940d2811a024404740b000a20158025006b009c01c205780ae00b0⟩, ⟨0xd91e7981f00eb04f0264122021,47,0x2400a18113026202ac06100a30174029c08800e9022c044808a01aa016002bc0af002502b8019c0368033004c00c80ab0158018c058002180ac0084014806b018a013806900ca80a201c203d80aa81020346048808e80eb⟩, ⟨0x6c8c1f00eb04f0264122021,25,0xa5034a0458053815e00e20570036011e035603c008d011d02be04800b00043015801080c5009c0348068c0ca80a2⟩, ⟨0xeb0600278130021,9,0x15800d805e002000f002be04800ac811f⟩, ⟨0x1b2307c03ac13c021,17,0x183001001b000100de02b006680c001ac035a068c07800c602be04800ac811f⟩, ⟨0x3647a9d075830013209404802040f204101e0080028005,34,0xa803000f60018064007801920208085010b019c054c0a880a5022c040407100a70150024c04e007100de01c005600f00234048808e815f024005880b0015e⟩, ⟨0x19e7075827812007102080fc06202e,15,0xe0018804d003a013c012015f02b2047c06e802702bc057008f0120⟩, ⟨0xcf3e6e42800eb06002d4140099043820007e03801a80c405c01f,21,0xbc008a02e00588047009402e4072004d00b200e00b280ff023e015403600f002be04800280064⟩, ⟨0x679f372140075830014009e04c824010e08001f80e006202e,33,0x45005402f005c805900b802c4071804d008e0088010801e006206c407f80c602b2047c016805201ec05540810122023a03ac03600f002be04800280064⟩, ⟨0x37af9e714809c049c0eb030810407e0310170080022005,18,0x43805b002a0170017804d00920088010800402be048002a800900a40554091011d⟩, ⟨0x6c8f3cf9b9ca403ac18009e04c82400f2020,61,0x86007a030c0170045002a02f00588087008e0124025000501720390026805900b600e00b280070366024c08b80e2036401900280039007800ec0d78009015e000807f80c602b2047c093812a02c4058001680e101ec015402a006c01e0057c090005202aa0408091011d01d605780ae011e⟩, ⟨0x33ce24e0a003ac18008003c808003e011,17,0x4d0070008801c803c0076015402a006c01e0057c090005202aa0408091011d⟩, ⟨0x1b23cf3e5241d60c004f02400f2020,42,0x41016c0000042c0390083015a03380a700a5022c029c049809c00e201bc03800ac036a00c400e00c5018c046808e815702b2047c092012702c4058007580dd00d803c00af802702bc057008f0120⟩, ⟨0x1b23cf383ac18009e04c82400f2020,28,0x36a00780d7803202ac00240da0002036c01540ae006c023c03c0063015f0240049c0b1016000a4038407b01550204048808e80eb⟩, ⟨0xdebe79849c0eb0600264100079020808003e011,60,0x5c005401e8087010c024c08b80bb01c4011402200bc017202c40020009015e000401280df02bc0570030005a02b4018402700480058012402d803800c80088010805002ca00e401e003b01e003c407f80c602be0480093812a005a03d8013015602b0015402a005202aa0408091011d⟩, ⟨0x6eaf53810007883ac1c00c004f024812007c030010406202000f8048022005,44,0x10801f00b8007d00ee0424040816b00e6041804c80f5010605280670151014a022000b006002b40138011002300a003c007880ff0234046c0ad816402480588004805202aa0408091011d01d600100ae0093⟩, ⟨0xdd58a404cc24e08003c41d60c004801f00da05d0208080022005,16,0xfc042003c804902ce020c06700a501100468091011d0248058808100a8⟩, ⟨0x1babd370a4049c10007883ac18009003e0104070030010007c022005,38,0xb400a5009203380018083001e005000d801503740060005804e02b4016c0300037007000d401d00f001e203fc08d0124024e058802a80a8014e002402901550204048808e8004⟩, ⟨0x3647948075830013c09904801e4082020,53,0xc1017204c407e0150021002c4053010a01c401200160049013406e40108050037605700d78009015e000806f002d01c203d8013005500a801480aa810202440474056009c00e0025003780a8014e01c40dc001e02ac03180190158036e03ac0b10160⟩, ⟨0x1b23075830013c09904801e4082020,36,0x21405980670153014a0388049008d01b803140de0101014e02a004e007100de01c005601b801e00468091011d02ba056c0b2016202c003ac019001e02ac05600db80c6⟩, ⟨0x1a6f08803c41d60e1068807c022005,9,0x8202d8042c039008302be04800ae009f⟩, ⟨0xd91eb272ec10007583841a009204801e40e005002480d404001f,21,0x16d02dc005c02b009a00a000440098075023004640b08121024805880b000090008000400f00c6⟩, ⟨0x8003fc1d60e106c034019e0c9050024810e060,7,0x50806c0090021802f407800ff⟩, ⟨0xd91e9bf3cc0f107582d413209204802040f206002800d404001f,37,0x149008c026c00180500020005000d0082038002ac051808a01cc01d00df815f024002bc0128026000802b0071009f037c024c0af015c000200780ab0158018c04900b10160⟩]
def os : List (Nat × Nat) := [(397,0xd9183e01d609e04001a00c2021), (398,0x6c8c1f00eb04f02000c2021), (399,0x3647a9c07883ac160099048821c0f2069), (400,0x7883ac1d00c90580264122087), (401,0xf107583a01a00b80580264122087), (402,0x1bab1550a404e025812704041e20cc06082000f2068), (403,0x1babd640a4049c0f107583a01820a004c824410e08003c81a0080005), (404,0x1b23d6403c41d60e0068827813208704001e4042005), (405,0x36460f80758278100021), (406,0x1b2312703ac1820b0050026412208704081e408000c), (407,0x6c8f5921fe0fe07d83e01e807c03c41d60d906082d41600a004c821c102040), (408,0x1b2307c03ac1820b004f026410e021), (409,0xd9183e01d60c10580278132021), (410,0x19490758278120021), (411,0xdd5e79c1d60c104302040f2071), (412,0x36460eb06082c413c09904302040f2021), (413,0xab04e02580fe84001fe0fd07c03ac1780b8058828013c099048821c0fc060), (414,0x6eac2000f807583041620a004f026412208703f01f00c0040), (415,0xd9183e01e00eb0608278132021), (416,0x6c8c1f00eb0608278132021), (417,0x1b23d6489382000eb070830414009204881c00c0040), (418,0xd91e9bc43a1e008003fc1d60e106e0364140092048821c0f2071034018009a029), (419,0x36460f8075830413c021), (420,0xd9183ac18009e04081e40e2021), (421,0xd6487f42000f807883ac1c20dc0500264122060), (422,0x1ac90bc04001fe0eb07083641a80d005002640fc07903a01a00c0038), (423,0x6b242000dc06c03401700a004c825010e060), (424,0x6c8f4df9e60fe04001fa0f107583841b80b5050026412208703f01e40c0035), (425,0xd91e9bf3cc27008003e01d60e106e036416a0a004c824410e07e03a01c00c0035), (426,0x1b23d37e7984e00f807583841b80b5050026412208704081c00c0035), (427,0xd91e7981f00eb04f0264122021), (428,0x6c8c1f00eb04f0264122021), (429,0xeb0600278130021), (430,0x1b2307c03ac13c021), (431,0x3647a9d075830013209404802040f204101e0080028005), (432,0x19e7075827812007102080fc06202e), (433,0xcf3e6e42800eb06002d4140099043820007e03801a80c405c01f), (434,0x679f372140075830014009e04c824010e08001f80e006202e), (435,0x37af9e714809c049c0eb030810407e0310170080022005), (436,0x6c8f3cf9b9ca403ac18009e04c82400f2020), (437,0x33ce24e0a003ac18008003c808003e011), (438,0x1b23cf3e5241d60c004f02400f2020), (439,0x1b23cf383ac18009e04c82400f2020), (440,0xdebe79849c0eb0600264100079020808003e011), (441,0x6eaf53810007883ac1c00c004f024812007c030010406202000f8048022005), (442,0xdd58a404cc24e08003c41d60c004801f00da05d0208080022005), (443,0x1babd370a4049c10007883ac18009003e0104070030010007c022005), (444,0x3647948075830013c09904801e4082020), (445,0x1b23075830013c09904801e4082020), (446,0x1a6f08803c41d60e1068807c022005), (447,0xd91eb272ec10007583841a009204801e40e005002480d404001f), (448,0x8003fc1d60e106c034019e0c9050024810e060), (449,0xd91e9bf3cc0f107582d413209204802040f206002800d404001f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 397 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x21710a883c3f91f40f9c7ca3b41d88ebc7523a61d20e787383781b58d906a43181880c145802a714e0a6c52027213789b44d6267131897c49a24c11908903ea1de0e787343961c20cd054024e121090031415c0ab050027810407803701980c806202880a4050027 else (if page<2 then 0x3ff1fecff27f63f69fb0fd47e73f31f24f3e7803bf9de8e3e71a38a9c38e0c7033801bf8df66fa37b1bd4de06e63561a80d146893331984cc063b31998c0c5861530317e4bee5e82f19784b765aa29c147ca2e4fe270134099c4cd26592c493249821e90ec872430 else 0x5752b895b6ad25672b0157eaba55caad9560aaf554aa85522a8d53a29bd4dca67526a92d494a25511a88143ca1a4f527913c09d74df26f13769b54da26b52e69664a1248d23c91d48ca45921e90e486a4292048f247523991be8cd460a27110e851427a08504081d)) else (if page<5 then (if page<4 then 0x6f63721b88dbe6dd36d9b60daf6d536a5b0cd856c135f5aeed62696b495a40ceb659b29990cc8464131f98f0c72638b1b184ec15608b03d81ac09604300d7f8bf95fb2fc57e0bee5f52f957bcbdd5e52f0d778b865bb2dd56e0b615ad2d51682b2757f2bc95e2aee else 0x84dc26a13309884bc25a10907f83ac1be0c305982c415e0ad05582a412e06b02e8103fd1fa8fc67d9be65f0cf5f7a53d19e56f28792bc91e42f2078fbc79e20f08779bb91db8ed9762bae1d64eae754ba85d3ee99749ba19d08e82730397dcaae1c70db855c04df7) else (if page<6 then 0xa4252068ef476a3ad1a68c9462a2fd17a895447a1bd06a8074019ffcfda7913a79c1cdae6c535f99dcca661528a8d8c5ae2cf1648af45622af1568aa45422931478a3451623910e886c43221710a884c4221ed0f1877c3b61d90eb86d435e1ad0d586a434a1910ba else 0x14e4a71d38a9c34dca6c531a9894bca58d27a931486))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4460 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 35, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4460 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 355) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4460 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4460) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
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
theorem origin2Pg355 : ∀ k : Fin 1, 4528 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 4603 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (355+k.val)-4528) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 356) : 4528 ≤ seedRef (i) ∧ seedRef (i) < 4603 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4528) := by
  have h := origin2Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4528 ≤ i) (hi : i < 4603) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4528) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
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
theorem origin5Pg356 : ∀ k : Fin 1, 4736 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 4799 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (356+k.val)-4736) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 357) : 4736 ≤ seedRef (i) ∧ seedRef (i) < 4799 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4736) := by
  have h := origin5Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4736 ≤ i) (hi : i < 4799) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4736) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4736+(i-4736)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4736) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg357 : ∀ k : Fin 3, 4854 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 4957 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (357+k.val)-4854) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 360) : 4854 ≤ seedRef (i) ∧ seedRef (i) < 4957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-4854) := by
  have h := origin7Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4854 ≤ i) (hi : i < 4957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-4854) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 4854+(i-4854)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-4854) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg360 : ∀ k : Fin 6, 4957 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 5088 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (360+k.val)-4957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 366) : 4957 ≤ seedRef (i) ∧ seedRef (i) < 5088 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-4957) := by
  have h := origin8Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4957 ≤ i) (hi : i < 5088) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-4957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 4957+(i-4957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-4957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg366 : ∀ k : Fin 5, 5088 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 5166 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (366+k.val)-5088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 371) : 5088 ≤ seedRef (i) ∧ seedRef (i) < 5166 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5088) := by
  have h := origin9Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5088 ≤ i) (hi : i < 5166) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5088+(i-5088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg371 : ∀ k : Fin 11, 5166 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 5245 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (371+k.val)-5166) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 382) : 5166 ≤ seedRef (i) ∧ seedRef (i) < 5245 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5166) := by
  have h := origin10Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5166 ≤ i) (hi : i < 5245) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-5166) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5166+(i-5166)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-5166) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg382 : ∀ k : Fin 6, 5245 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 5299 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (382+k.val)-5245) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 388) : 5245 ≤ seedRef (i) ∧ seedRef (i) < 5299 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-5245) := by
  have h := origin11Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5245 ≤ i) (hi : i < 5299) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (i-5245) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 5245+(i-5245)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt11 (i-5245) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg388 : ∀ k : Fin 9, 5299 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 5349 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (388+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 397) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5349 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-5299) := by
  have h := origin12Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5349) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (i-5299) := by
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt12 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5349, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs360 : i < 360
  · by_cases hs356 : i < 356
    · by_cases hs355 : i < 355
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs357 : i < 357
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs371 : i < 371
    · by_cases hs366 : i < 366
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs382 : i < 382
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs388 : i < 388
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
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13]
  by_cases h : i<5349
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5349 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5349) hj
    change Sat f (wantedMask (i-5349))
    rw [q]
    exact outGood f good _ hj
