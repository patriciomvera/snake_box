import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0xcd1046013005801c0080010005, 0x248064012005, 0x94012005, 0x2480a4012005, 0xa404a005, 0x19404a005, 0x4a00ce04901c00dc052005, 0x26812408a005, 0x2a812408a005, 0x32812408a005, 0x9c012007, 0x4600b00380100064028007, 0x1b806402e007, 0x9c02e007, 0xcd1046013005801c0080028008, 0x4600b0038010006402c008, 0x4a00d00380148098048008, 0x4a00d003801800a4048008, 0x5200d00580248118088008, 0x5200d00580280124088008, 0x112009, 0x4700b803c010007402800c, 0x11a00d, 0x19d012586401c20cd0580280110010, 0x122011, 0x41207202d01580a8012, 0x43007202d01580a8012, 0x126013, 0x32ec013, 0x4600b0038010006402c014, 0x74032015, 0x154032015, 0x15403a015, 0x4a015, 0x66015, 0x7a015, 0xea015, 0x9b01d807c03801b80c804c016, 0x1b807c032017, 0x334419806c02fc126018, 0x6688130018, 0x20808403a019, 0x20808403e019, 0xce80184042019, 0x104072019, 0xcd106701780a004d025011801c, 0x668813801c, 0x20808403e01d, 0x92c03e01d, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3081740aa01d, 0x3e81840ba01d, 0x13a01d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x30810404201f, 0x2080fc06e01f, 0x30817c0ae01f, 0x3f81840be01f, 0x14003f81c408203c01c00dc052020, 0xa001f40c204101f00e0060020, 0xb002000c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700b0020, 0x608104062021, 0x19a20cf02f816e09f04d02380c2021, 0x8500e806c0340194088024, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x388104062029, 0x104072029, 0x3881a40ca029, 0x3881a40ce029, 0x6d4b6460e607201e40d2029, 0x67f015802c, 0x3e81c40da02d, 0xd2067f415c02e, 0x1bc07e02f, 0x3881a40a2031, 0x162031, 0xdb03d81700b7059029812c036, 0x4ce036, 0x104072037, 0x3f810407e037, 0x3f81dc0ae037, 0x5f82dc14e037, 0x7b82dc14e037, 0x5e010007903a01a00b0038, 0x1e4082039, 0xd37690417403a, 0x1ec07e03b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x1f408203d, 0x494040, 0x5e00f207403881a00b0041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081e40e2041, 0x4081f40e2041, 0x4081f40f2041, 0x18a045, 0x28813c092047, 0x2b813c092047, 0x33813c092047, 0x18e047, 0xd4e69b4190048, 0x28813c09a049, 0x30814409e049, 0xe603b01b80cd065031011804c, 0xe603b01b80d0066832811804c, 0xe603b01b80d0066832818804c, 0xd646a6c19804c, 0x27e133092c1f404c, 0x3881840a204d, 0x3081740aa04d, 0x3881b40ca04d, 0x3e81b40ca04d, 0xe703b81bc0d0067832811c04e, 0x9f819e04f, 0x3881b40d2051, 0x1a2051, 0x35edac706b03500ac054, 0x1d40ca055, 0x1e40ea055, 0x1aa055, 0x5e0100079034019c0c2057, 0x3c81dc0ce057, 0x1ae057, 0x2f008003c81d80d0058, 0x3649af507003680c005a, 0xd926bdc1b405a, 0x1ba05d, 0x1be05f, 0x1b24d638380126060, 0xd916b1c1c0060, 0x998494060, 0x7083741b2061, 0x70837c1ba061, 0x99c1c2061, 0x21103901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x3c81c40d2065, 0x3e81c40da065, 0x1e40ea065, 0x3c81c40d2067, 0x1d606b, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0x6eab592072, 0x6ea3642072, 0x6eab646072, 0xd926b1c126073, 0x6eab58e073, 0x1f40f2075, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0xdeb6ea41f807c, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x34c0e605702a014e086, 0x34c0e605b02b814e086, 0x38c0e606b033818e086, 0x33a024b0c8034019a0b00500244110087, 0x548244112087, 0x6401a00b00500244118087, 0x25c11e087, 0x29c11e087, 0x126087, 0x6401a00b00500244118088, 0x10e02c01580a004e024411c088, 0x6401a00b0050024411c088, 0x3300b80500264126088, 0x6601700a004c8258128088, 0x6a01700b00548298148088, 0x6a01d00b805802a4148088, 0x3500e805802a414c088, 0x1f80d404001f20e806c02c0152088, 0x7201d00d80680324188088, 0x19907403901b00d4066032418c088, 0x7201d00d8068032418c088, 0x48823c11a089, 0x648264122089, 0x6482a4122089, 0x49421d05f02e814009f04e025811c08a, 0x12608b, 0x6701780a004e826812808c, 0x6701b80bc050027412808c, 0x66827412208d, 0x68833412208d, 0x18c06602b013808d, 0x67827c12208f, 0xce80284132091, 0x70828413a091, 0x70828413e091, 0x708304142091, 0x19d01258304142091, 0x6082c4152091, 0x7882c4152091, 0x788304162091, 0x3e00f10758384182091, 0x688334192091, 0x68833c192091, 0x788344192091, 0x70834419a091, 0x78834419a091, 0x7883841a2091, 0x12a093, 0x12e093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x6c93592093, 0x6701b80bc0500274134094, 0x274132095, 0x14a095, 0x2e4152099, 0x304172099, 0x708364192099, 0x7c8364192099, 0x49609a, 0x30417a09d, 0x3f417a09d, 0x6082fc16e09f, 0x70837c19e09f, 0xe004001820be05e02e01600a0, 0x1ea0a5, 0x3041720a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x7c02000f107703b01a00b0, 0x4ce0b6, 0x3041720b7, 0x7e02000f907b03d01920b8, 0x7e02000f907a03a01b00b8, 0x3e41820b9, 0x1d60bb, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41e20c1, 0x8083fc1f20c1, 0x1c407203501900c5, 0x1c407203501980c5, 0x68833c1920c7, 0x7a01f00f007483981c80c8, 0x7c83841b20c9, 0x1d60cb, 0x7701f80e006e83681a80cc, 0x7083741aa0cd, 0x7083741b60cd, 0x1b22d6383681ac0d4, 0xd7a6b1c1ac0d4, 0x3f010007c83d81d00d8, 0x8083841ba0d9, 0x3f810007e83e81d80dc, 0x9984940e0, 0x8083f41e20e1, 0x8083f41f20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3a20eb, 0x347c0eb, 0x34d80eb, 0x410119, 0x420119, 0x42a119, 0x432119, 0x37ae119, 0x37ae11d, 0x422129, 0x37ae129, 0x37ae137, 0x37ae141, 0x422149, 0x37ae161, 0x428179, 0x37ae179, 0x37ae17d, 0x46218d, 0x438191, 0x448191, 0x452191, 0x462191, 0x438199, 0x440199, 0x450199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x44819d, 0x45019d, 0x46219d, 0x43a19f, 0x43a1a7, 0x44a1a9, 0x4521a9, 0x4621a9, 0x43a1b7, 0x4481c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x43a1c7, 0x44a1c9, 0x4521c9, 0x4421cd, 0x4481cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4421dd, 0x44a1e9, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x44a1f9, 0x4581f9, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4fe24a, 0x3345977, 0x33a19a3, 0x3535a6d, 0x3539a6f, 0x3755a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x36f9b23, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x7f02000fd07d03b01c20cd, 0x4a00d004101800a4048008, 0x334411804c024c0b003801b8080014008, 0x6eab58e093, 0x8600e805c02c0154088005, 0x1a6ed1f8300174040, 0x7e01f20f607a03a01b00a9, 0x5200d0058028012408c005, 0x10006f030417c0b8058027c13a09a, 0x32210007903c41a00ba05802a4110087, 0x364a0eb, 0x6601c20c905c0280132093, 0x34dc0ba05702b0150028, 0x3f810007e83e41d60c1, 0x6d81fe0f905c02dc14c093, 0x1bd7d7b6b1f3a00fa07883b81d80e105c02dc16009303c81a00b0037, 0x1af6d6385e012607903881a00b0037, 0x3300a90500264126091, 0x930148064014009, 0x34dc0ba05b02b8158036, 0xfd07c83ac150093, 0x6f5f4dc0ba05702b012607d03881a00ca029, 0x1a6e05d02b815800b, 0xce8067816e0a004981840be057, 0xdeb83a412605a, 0x6d4b64612807303900d003801800a4010007, 0x6f5c1d60c804982440b4058, 0x7001e20eb05e02e016e0b0050024c042019, 0x33a024a08c0284122058, 0x6f5f5ec0f107583a01920a904982440d0058, 0x35edac70bc024c10007903881a00b0017, 0x3649af6d6385e020209303881a00c0058, 0x11284001f20e806c02c0152088, 0xdeb84001f20eb054826012609102d0160040005, 0x37ae0eb054826012609103401680b0005, 0x3649ac7ce804001f20e806482c01520a00498220042019, 0xd646a6c2f810007d03e41d80e807083241600a9050027412608803a01c80e203c, 0xce808902c00e0050027412608003081600ae020]
def ts : List Step := [⟨0x6f5f649a9bce804001f40f907603241600a9050024c11007102d0160032007,41,0xfb00b603c805e00bb02ae04f80c7806501f201580440112031c00c0040002000420098012800d031a0488094812c0304039004480e1021c038006f80a202c6057c07980ff005c018c07600dd⟩, ⟨0x37afaf6d63e74012607903881a00b0019,15,0xb4047001f00ac00980c4017a00d00190091012b005c018c07600dd⟩, ⟨0x1bd707582a413009304881a00b4058,63,0x164013800c01000160007016c0042009002b000d022402a80168101020606240c8009c032200040c6002e0054037c0700063024c04ac08b811a02da05980c000fe01ec03d40af8186023605840b200e40244034407f80ec01ba030c04d8187030802240708182013c02880ba00e201c6058c0b0011d⟩, ⟨0x4941f807c83d01d00c905b82a414e099,9,0x560224016c080817001f803ac07980ff⟩, ⟨0xdeb83ac15209304881a00b4058,60,0x1080238040009400ac020804b817a00d0019004e0193015a03c805e00bb02b004fc09e8135026804c80bd81920136061c06180d101e6037c05a00e000c603fc095818201ec045408b008901c205980718168013c02880b18160023a03880c20186023605840b200e402e8048807600dd⟩, ⟨0x1af613307c036c17807582e014c09304881e40d0058,30,0x2a817d02f4029804d808701a80198089008e01b8037803180ff01d8037407a80f601fc038c0b0816401c80278051016302c004740ba00e2⟩, ⟨0x1af60bc03ac1d00c9054028013209304881e40d0058,32,0x1ee035c069809b02f401580ca80ac02a804f40a08134026402e006100e9016803fc07600dd01ec045808b811801c60278051016302c004740ba00e2⟩, ⟨0xdeb899c1d60b004c024c0f206802d0160070008,39,0x220016817901f405b007c805601fe03b006e8122022e046008d010e01c0037c0c000fe01ec03d404d81910054057c08d816102c8039004480e1013c02880ba00e201c6058c0b0011d⟩, ⟨0xdeb83ac12609103c81a00b4058,44,0x4c004002e002d00cc02380cb80d3013606440be002a032c03fc095818201120384071809e0144058c0b0011d01c406000af8184030c046c091004b02ec065007b016102c803900ba00fe01ea018c07600dd⟩, ⟨0xdeb83ac1300930340160052020,25,0x12001e008c00080110020000809101250096018c07600dd02f800a80af811b030005840b200e402e803f807b00f5⟩, ⟨0x6f5c1d609804981a00b0029,36,0x180c18013008a06640be002a003a031407f8125022a0458071818001fc03d807a8168013c02880b18160023a03880af811b02c2059007201740096018c07600dd⟩, ⟨0x4a01d609303400c0052008,28,0x180c18013003a031408a811601c606000b0816401c803f807b00f502d00278051016302c004740ba00e20096018c07600dd⟩, ⟨0x19907403981c80d80660324126088,14,0x8300ae017c02fc08280df016803800a30132028804cc0a40134⟩, ⟨0x3380cd0500274126091,7,0x32006300ed01b603fc07600dd⟩, ⟨0x1b24d63e74033c0cf050024c04201d,13,0x3901e003e401d008c011c00c401980dc00c603fc07600dd⟩, ⟨0xf806d82800f9075829812609103000f0052020,24,0x7e02a804d817801a803e402b008c011c038c0b6809e0144058c0b0011d02e80388025806301fa03fc07600dd⟩, ⟨0x6eaf3a02670db06782c00f9053028012608003081700b0020,13,0x39007c022c055004402f0024407c80dc01fa03fc07600dd⟩, ⟨0x6f5c1d609304881a00b4058,94,0x2400520092014402f004f00be014004a004000c201800bf804a014c029404d810f01f803500808112034000dc033819f033c00c00ce80ae00de030006a819c015805600aa01480270051809e8141027804d409a0133026403ac05c00c203340188054817e01fa02700cc004b02ec065005a00e000c603fc09381290258060807a80f601fc045408b016d02cc038c0b4009e0144058c0b0011d01c4057c0c20186023605840b200e402e8048807600dd⟩, ⟨0x6d4b6460e607201c40d2029,3,0x250026004d⟩, ⟨0x8c03ac1c20c905c024c12206902c00a404001d,36,0x2000800be002a02ea04d80ab00d401360688025806301fe045408b00e3030003f807b00f502d00278051016302c00474071015f030c046c0b0816401c805d007600dd⟩, ⟨0x6f5f5ec0f907583a01c20cf064824c122069030816004001d,59,0x10401e807e010001800110026002e00dc034803a0152026c00c00cb02ee035005a80b702b4054c097818a018603440bb01a30210040407e80df01c003fc0918129025803d407b00fe01c605b404f00a202c6058008e80e2030c046c0b0816401c805d009100d6006a018c07600dd⟩, ⟨0x6d4b6460e607201e40e2069,3,0x25004a8098⟩, ⟨0x37afaf607583a01c20cf064824c122069030816004001d,59,0xdc054801702d400800650018005402d40bd8159025a04c409b015202ac040006a009b034a030c0688176009c02700d200350070018c07f812301ea03d807f0115022c045c08d016d02cc038c0b4009e0144058c0b0011d01c4057c0c3011b02c205900720174024403b006e80d6⟩, ⟨0x33441f107703a01c80e106783281920a004982440c201c,26,0x6080be00f80414048008f033a03940178147028a053809d815302a2055806f80db00fa057406b00ed006003fc07600dd⟩, ⟨0x37ae0eb070833c12609103081680b0020,63,0xc5819002f600a40ce00f1033a050809c818a0210040406180d101e602700bb01a50344026c06a01a701da00c00d3001d018a03fc0c10115022c045c08c011a02120224070816601c6060007f00f601ea05a004f00a202c6058008e80e202be06100c3011b02c205900720174024403b006e81a1⟩, ⟨0x1af6d63e7402c00e00500274126071030816009a020,21,0x13c030204dc04000e500f20228021004300f0037c07000db01f20448032806301da03fc07600dd⟩, ⟨0x1af6d646a6f3a016007003401600a004e824c12208803881840b0020,8,0x26002d409d00c8033a01d80d48163⟩, ⟨0xdebebdb58e0e004981c40d206102c008003e01d,19,0x20001b003d0084010c02980340078037c07001270252015c02b011200ca018c07600dd⟩, ⟨0x1bd7da96bdb591a9bce803981c80e006783241740ae056024c12207103481840b0020,28,0x16c031007780cb007406ac01801aa018603440bb01a2018a037007f812901c6058c0b0816402be061809100d601f2044807600dd⟩, ⟨0x21d06782e816e0a004f8270126091,8,0x18803bc06580c501b803fc07600dd⟩, ⟨0x3344118064824c12208902c00dc04000a,7,0x5b0061001600ae018c07600dd⟩, ⟨0x10e84601d60cf05b824c12205801b808003a019,17,0x1f0050008001d01ad007003f80c3011b02c20590072017400ae018c07600dd⟩, ⟨0x1bd7075833c12609103081680b0020,71,0x408078810a00b4067407280ed017800c00bb01af02f805b001500b9035c053c0a18140027604d80a9015102ac03dc069809b035803e802b80f900ac04480d400df01b6037003180ff0304045408b01170230022407080e3030003f807b00f502d00278051016302c00474071015f030c046c0b0816401c805d009100ec01ba068406b0184⟩, ⟨0x3e20e807203841a00c905b82a414009d0498244110037,23,0x44007880be00b4041405e019d01ca051c0a28143028004ec0a9815601be036c07d00d101da03fc07600dd⟩, ⟨0xdeb83ac1c20a904c024c12208803881680b0020,38,0x81900316040404e01a5022a045808b811a02cc038c0c000fe01ec03d40b4009e0144058c0b0011d01c406100c30122034200a80af811b02c20590072017401a203fc07600dd⟩, ⟨0x1bd7075833c13009304881680b0020,45,0x30035e06c40a880d4013606c80bb017c02d800a807f8182022a038c04f00a201c4061806b008c02c6058008e80f900ae018c0d70056011c06c007600dd0308057c08d818002c20590072017401fc03d807a8122⟩, ⟨0xdeb83ac19e09304881680b0020,58,0x5e810101a202700bb01a50346026c01800d4033a05600aa013f0270067009a8134026603a805c01b301f406b807c8056011802380d800ff0304045408b016601c6060007f00f601ea05a004f00a202c6058008e80e202be06100c3011b02c205900720174024403b006e81a1⟩, ⟨0xd926b1f3a00e807303901c20cf06482e01400990498244110021,11,0xc00ce819e027004f00ce0133026403a805c015f⟩, ⟨0x6c9358f9d007403981c80e106783241520a00498244110021,22,0x9e012e007202dc07c80f00196023801d002d005800a80da80d101e6037003180ff01d803740af80d6⟩, ⟨0x3ac1d00e1067832414009304882200d2021,42,0x65803a016e00b0098802a02ac06d406a00d301fa026c04e01a2009c05d80db006301fe03b006e80f501ec03f808a811602cc038c0b4009e0144058c0b0011d01c4057c08d816102c803900ba00d6⟩, ⟨0x3ac1d00cf064828012609104401a40b4021,32,0x278011809900ef019602e001d002a01f400ec01680f9011004480db80e100c603fc07600dd021c058c0b0011d01c0037c0af811b02c205900720174⟩, ⟨0x6f5c1d60cf04982440b4058,53,0x17201de034c08080fd01f203c004d809c0118023801d003003440138016802c005605d801500c3018406e00da006301fe060807a80f601fc045408b016601c605a004f00a202c6058008e80e202be06100c3011b02c205900720174024403b006e81a1⟩, ⟨0x7883ac1c20a00498244042019,22,0xa18156030a035006980ed006000ac031815f01f403e4047002d023605840b200e402e803fc07600dd⟩, ⟨0x1b23d3707c03900ee07603a01cc0e4068032418c0ba05702b013209304882200e4069,16,0x1ee034404d8176034a013804e00eb018003fc07600dd02cc05a004f00e2⟩, ⟨0xd91e9b81dc0ec07403981c80ce06482e81700ae056028013209304882200e4069,21,0x9c01d606940ce009b01aa035c0dd80ae02a805200a30134026402e005a00e002cc05a004f00e2⟩, ⟨0xdeb66881d60d1064026412207103681940ba055,35,0x1cc082014b028a04e809c80c701dc03980180036011a032406c0076015001e804b0115022e042405080a002ca027c051816302c00474041808a0198046c0b10169⟩, ⟨0x66882320eb068832012206802d016009e005,44,0xf201d804680d901b402680de802a000600540b700470102001c005801b012601b4037017100fe045408b0165003c057808f0120024204a008f80a102ce027408c807002c8027c051816302c004740b48122⟩, ⟨0x11907883ac1a009103401680b004f0268124024005,51,0x5640a9011101f0044c04680a800f2022803d80d202dc011c04081760036024c002000500da01b800a8171001201c407a80f601fc045408b01170230046808f0120024204a008f8162014202800b28167013a046405181690244058c0b0011d⟩, ⟨0x3f41e20eb070834019a0b0,8,0x2a8056c07c016a0226045c08c011a⟩, ⟨0x5200d00580278124088008,3,0x1b000a8014⟩, ⟨0x1d60dc06803341600a0048823010e04c,6,0x98814d016201d008b8109⟩, ⟨0xce807341e20eb070834019a0b00500244110087,7,0x3fc06a00af02aa04c40a6014d⟩, ⟨0x23106802c01520a004c8244110087,10,0x7380ba017202cc05900b7028004c409b00e8⟩, ⟨0x66882320f107583a41c20d0048821c0fa06802c0124012005,34,0x2e005d015605bc07c00d402ac071005200a7019803d0069002a02ec000c002801601ea03d807f0117023004700b2816302c004740950120023605880b48122⟩, ⟨0x4641e20eb07483841a00cd05802a4122087034019c0b0057,30,0x68001902de018c0b9806a0156021c04280a701e802c000d00fe0232047009501200236058805401c00140028c0b4816502c6058008e8122⟩, ⟨0x19d0cd10384142091,7,0xc8018003a01fe033406700cf⟩, ⟨0x27e08c83ac1800670260124052005,14,0x40056009601dc0b780ff01fc046808e0124023e05880b48122⟩, ⟨0x19a213f04641e20eb07483841a00b0048821c0d005a02c013c092005,44,0x21a043008580750292054806a01c802ec0718043001c01240028005806b0382071405401c0013203d407b00fe022e04240908128023e058805080a002ca01d80df801e02bc027c051816302c004740b48122⟩, ⟨0x8c83c41d60b104881a0092005,17,0x16b000a00180b7817601a6034802a00f501ec03f808e0124023e05880b48122⟩, ⟨0x66884fc11907883ac1d20d0048821c0d005a02c013c092005,45,0x1c201900330018002a006c0228001816e03820204005801b012601b4037017100e402340e481ca00ec06fc08a811602ca00780af011e024204a008f80a10236058804f8167013a046405181690244058c0b0011d⟩, ⟨0x1fa0eb06e034019a0a004e826412204c,9,0x13b029a031c03a00c801dc039808b8109⟩, ⟨0xe683f41e00eb07483841b80c8,11,0x450088810702b805400a6014a022a045808b811a⟩]
def os : List (Nat × Nat) := [(400,0x6f5f649a9bce804001f40f907603241600a9050024c11007102d0160032007), (401,0x37afaf6d63e74012607903881a00b0019), (402,0x1bd707582a413009304881a00b4058), (403,0x4941f807c83d01d00c905b82a414e099), (404,0xdeb83ac15209304881a00b4058), (405,0x1af613307c036c17807582e014c09304881e40d0058), (406,0x1af60bc03ac1d00c9054028013209304881e40d0058), (407,0xdeb899c1d60b004c024c0f206802d0160070008), (408,0xdeb83ac12609103c81a00b4058), (409,0xdeb83ac1300930340160052020), (410,0x6f5c1d609804981a00b0029), (411,0x4a01d609303400c0052008), (412,0x19907403981c80d80660324126088), (413,0x3380cd0500274126091), (414,0x1b24d63e74033c0cf050024c04201d), (415,0xf806d82800f9075829812609103000f0052020), (416,0x6eaf3a02670db06782c00f9053028012608003081700b0020), (417,0x6f5c1d609304881a00b4058), (418,0x6d4b6460e607201c40d2029), (419,0x8c03ac1c20c905c024c12206902c00a404001d), (420,0x6f5f5ec0f907583a01c20cf064824c122069030816004001d), (421,0x6d4b6460e607201e40e2069), (422,0x37afaf607583a01c20cf064824c122069030816004001d), (423,0x33441f107703a01c80e106783281920a004982440c201c), (424,0x37ae0eb070833c12609103081680b0020), (425,0x1af6d63e7402c00e00500274126071030816009a020), (426,0x1af6d646a6f3a016007003401600a004e824c12208803881840b0020), (427,0xdebebdb58e0e004981c40d206102c008003e01d), (428,0x1bd7da96bdb591a9bce803981c80e006783241740ae056024c12207103481840b0020), (429,0x21d06782e816e0a004f8270126091), (430,0x3344118064824c12208902c00dc04000a), (431,0x10e84601d60cf05b824c12205801b808003a019), (432,0x1bd7075833c12609103081680b0020), (433,0x3e20e807203841a00c905b82a414009d0498244110037), (434,0xdeb83ac1c20a904c024c12208803881680b0020), (435,0x1bd7075833c13009304881680b0020), (436,0xdeb83ac19e09304881680b0020), (437,0xd926b1f3a00e807303901c20cf06482e01400990498244110021), (438,0x6c9358f9d007403981c80e106783241520a00498244110021), (439,0x3ac1d00e1067832414009304882200d2021), (440,0x3ac1d00cf064828012609104401a40b4021), (441,0x6f5c1d60cf04982440b4058), (442,0x7883ac1c20a00498244042019), (443,0x1b23d3707c03900ee07603a01cc0e4068032418c0ba05702b013209304882200e4069), (444,0xd91e9b81dc0ec07403981c80ce06482e81700ae056028013209304882200e4069), (445,0xdeb66881d60d1064026412207103681940ba055), (446,0x66882320eb068832012206802d016009e005), (447,0x11907883ac1a009103401680b004f0268124024005), (448,0x3f41e20eb070834019a0b0), (449,0x5200d00580278124088008), (450,0x1d60dc06803341600a0048823010e04c), (451,0xce807341e20eb070834019a0b00500244110087), (452,0x23106802c01520a004c8244110087), (453,0x66882320f107583a41c20d0048821c0fa06802c0124012005), (454,0x4641e20eb07483841a00cd05802a4122087034019c0b0057), (455,0x19d0cd10384142091), (456,0x27e08c83ac1800670260124052005), (457,0x19a213f04641e20eb07483841a00b0048821c0d005a02c013c092005), (458,0x8c83c41d60b104881a0092005), (459,0x66884fc11907883ac1d20d0048821c0d005a02c013c092005), (460,0x1fa0eb06e034019a0a004e826412204c), (461,0xe683f41e00eb07483841b80c8)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 400 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1f30f807b63cf1e58f147843af1d60e9c74239f1ce8e707323981c98c7062630d1840c146002cd15d8ac455a2ab1550aa05482a214109fc4fc27513889a04621d70cf05f42a014e0a1050027013407f83ec1ee0e805902c41600aa053028c08c04502200e000a003 else (if page<2 then 0x3999cace386fb3709b80db26d63681b34d986ca3641a4cd2068d34119b8cda66c33498dcc6a63431798b8c5a62831217a4bca5e42e71728b6a5ae2ce166cb1c5842bf95f4aea54f2a29488a2e504272932898e4c225d92d88a644e218109081440420110047fe3f1 else 0x4c025fd2f69784baa5cd2d696a4b3a5952c692e48f246d22a90747a23911c28df461a3011788bb44ca25112288d44221f90f487943c21d90ea870432a1910aa82540a20410167fd3fe1fe0fe67ef3f61f74fb07c83dd1ec0f2678c3bd1de0ee67713ae9d6ceb273b)) else (if page<5 then (if page<4 then 0x631b0fd862c2b614306d830bf95fb2fb97a8bb65d2adc567cb33595ac49622aec56c2b5d5a6ad154a2a354eaa7153829bd4dca6d53629ad4d2a6653229654aca55529a9454a0a4f526a91d48ca42520a8f9478a3a506a7b13cc9e24e7a72d37a9aa4c8a63530a982 else 0x75e3aedd66ea77533a91d46ea2750ba69d32e9874b3a55d1ee8d7463a29d06e6a72eb96dc6ee036f9b799bb2dd66dfb6c9b62db06d7b6b5ae0d6f6b6b5b1ad6d6a6b4b565a9ed3f69eb4eda54d16689b3d59e8ccf666b30d984cae650322d8fcc7463631a58cac64) else (if page<6 then 0x935c9a64c517c899c29a14309884a422e0cf05882ac0b204cff67f9bfc5fe0fef7debee1f08f807bfbdededef6c7b5bda9ed2f677ad3d61ea8f477a33d15e88f3b79cbcc1e5ef2e796bcb1e56f1b7843bd5de8ef37793bc5de0ee6772bb75db2ed876b3b4dd8aebe else 0x962cb125872c29604afa5732b795b4ad25632b09524a7a51526c))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3973 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3973 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3973 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3973 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3973 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 42, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 3973 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 362) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg362 : ∀ k : Fin 7, 3973 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 4104 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (362+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 369) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 3973+(i-3973)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-3973) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg369 : ∀ k : Fin 8, 4104 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 4257 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (369+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 377) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg377 : ∀ k : Fin 2, 4257 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 4340 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (377+k.val)-4257) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 379) : 4257 ≤ seedRef (i) ∧ seedRef (i) < 4340 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4257) := by
  have h := origin3Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4257 ≤ i) (hi : i < 4340) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4257) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4257+(i-4257)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4257) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg379 : ∀ k : Fin 1, 4340 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 4414 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (379+k.val)-4340) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 380) : 4340 ≤ seedRef (i) ∧ seedRef (i) < 4414 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4340) := by
  have h := origin4Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4340 ≤ i) (hi : i < 4414) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4340) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4340+(i-4340)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4340) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg380 : ∀ k : Fin 1, 4414 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 4499 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (380+k.val)-4414) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 381) : 4414 ≤ seedRef (i) ∧ seedRef (i) < 4499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-4414) := by
  have h := origin5Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4414 ≤ i) (hi : i < 4499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-4414) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4414+(i-4414)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-4414) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg381 : ∀ k : Fin 5, 4701 ≤ seedRef (381+k.val) ∧ seedRef (381+k.val) < 4755 ∧ seedMask (381+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (381+k.val)-4701) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 381 ≤ i) (hi : i < 386) : 4701 ≤ seedRef (i) ∧ seedRef (i) < 4755 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-4701) := by
  have h := origin9Pg381 ⟨i-381,by omega⟩
  rw [show 381+(i-381)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 4701 ≤ i) (hi : i < 4755) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (i-4701) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 4701+(i-4701)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt9 (i-4701) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg386 : ∀ k : Fin 14, 4755 ≤ seedRef (386+k.val) ∧ seedRef (386+k.val) < 4806 ∧ seedMask (386+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (386+k.val)-4755) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 386 ≤ i) (hi : i < 400) : 4755 ≤ seedRef (i) ∧ seedRef (i) < 4806 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-4755) := by
  have h := origin10Pg386 ⟨i-386,by omega⟩
  rw [show 386+(i-386)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 4755 ≤ i) (hi : i < 4806) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh10) (i-4755) := by
  simpa only [show 4755+(i-4755)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt10 (i-4755) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4806, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs379 : i < 379
  · by_cases hs369 : i < 369
    · by_cases hs362 : i < 362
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
    · by_cases hs377 : i < 377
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
  · by_cases hs381 : i < 381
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
    · by_cases hs386 : i < 386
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
theorem osLen : os.length = 62 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 62, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<62) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<62) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11]
  by_cases h : i<4806
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4806 < 62 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4806) hj
    change Sat f (wantedMask (i-4806))
    rw [q]
    exact outGood f good _ hj
