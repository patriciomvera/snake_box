import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xcbb002800c004, 0x6c00c004, 0x40805400e006002a004, 0x34012005, 0x37ae09802e016008202000e8064028005, 0x2500300148098032005, 0xcd106601700a00498044012007, 0x4600b00380100064028007, 0x4400600200088038018008, 0x4600b00380100064028008, 0x4a00700300148098048008, 0x930148064014009, 0x112009, 0xdeb824c0d0030014808003200a, 0x42206a01d00b805800a, 0x1a00b, 0x69bb3a200b, 0x34d800b, 0x4700b803c010007403400c, 0x6f5c0d803c01800b404800c, 0x16807402200d, 0x11a00d, 0x88014008202d010007402200e, 0x11e00f, 0x65d8120010, 0x28813c092011, 0x30814409e011, 0x38814409e011, 0x3881840a2011, 0x4700b803c0100074034014, 0x4700b80410100074034014, 0x6f5c0e803c01c00c8048014, 0x74032015, 0x1740aa015, 0xea015, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x37afaf6d63e74012607903881a00b0019, 0x35edac704981840b2019, 0x23409a02d00e803c01b, 0x1ec0b601b, 0xce804001820bc05b82c0140096048021803c01c, 0x334410006082f81700b0050027c13409604a024010c01c, 0xcd106701780a004d025011801c, 0x668813801c, 0x8c03ac1c20c905c024c12206902c00a404001d, 0x30817409a01d, 0x3e81740b601d, 0x3e81840ba01d, 0x13e01f, 0xb002000c205e02e01600a0020, 0x60810407e021, 0xb4052025, 0x5b80fc06e027, 0x1a40ce027, 0x14e027, 0x34dc0a801d00b8058028, 0x34800c105880b8058028, 0xd376744150028, 0x67f0150028, 0x69b0150028, 0xbc04a010007903380dc060029, 0x3881a40ce029, 0x1a6ece880e805c02c, 0xd3600e805c02c, 0x67f015802c, 0x3e81b409a02d, 0x3e81b40ca02d, 0x3e81c40da02d, 0x15a02d, 0x34859fd05b02b806c02e, 0x1a4005b02b806c02e, 0xd2067f415c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x15e02f, 0x5c010007103701a00a0030, 0x5c010007103701b00a0030, 0x5c010007103701b00d0030, 0x60810407e031, 0x5b80fc06e033, 0x68f836c0be05c0298126036, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x34dc0ba05b02b8158036, 0x1a6ece882d815e036, 0xd2067f416c036, 0x68f816c036, 0x4ce036, 0x3f810407e037, 0x99816e037, 0x5e010007903b01d00b0038, 0x60810407e039, 0xd37674416c0ae056810407e03a, 0x2f40fa03f01ec0b403a, 0xd3668fc17403a, 0xd37690417403a, 0x1ec07e03b, 0x5f010007d03a01b00b803c, 0x60810407e03d, 0x60820408203f, 0x3f81ec0be03f, 0x3f81ec0de03f, 0x3f81ec0ee03f, 0x17e03f, 0x494040, 0x5f010007d03601940b8041, 0x6082e4162041, 0x6082f4162041, 0x80830417a041, 0xd4e69b4190048, 0x6a68190048, 0x30814409e049, 0x38814409e049, 0x3881840a2049, 0x1ca06d033819604a, 0x1ec0b604b, 0x6b235361cc0c603b01a00ca06202b012004c, 0xd646a6c19804c, 0x3881840a204d, 0x3e81840ba04d, 0x3e81c40da04d, 0xd646a6c19c04e, 0x6b1819c04e, 0x3881840a204f, 0x7081840ba051, 0x1ac606702400c2051, 0x1a2051, 0x6f5c1d609304881a00b4058, 0x6f5c1d60cf04982440b4058, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0x1ec0ba05b, 0x3f81f40f605b, 0x3e81ec0da05d, 0x1ba05d, 0x1be05f, 0xf004001c20de06c0340140060, 0x998494060, 0x7083641a2061, 0x7083741a2061, 0x7083741b2061, 0x70837c1b2061, 0x70837c1ba061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0xda86c8c1cc066, 0x1b50d9181e40e2069, 0x1d2069, 0x36460f007501c80e006a, 0x36460f807501e00e406a, 0xdbf6d441d406a, 0xf606b, 0x1da06d, 0x1de06f, 0xdbe6c841e0070, 0xdbf6d441e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xf6073, 0x1f40f2075, 0x1ea075, 0x1ee077, 0xda86c8c1f0078, 0x9281f607b, 0x6eac1f807c, 0x6eac1fc07e, 0x1fe07f, 0x31c0ce057024011e086, 0x21d05f02b814009f04d0258120086, 0x34c0e605702a014e086, 0x126087, 0x6a01d00b805802a4148088, 0x6482a4122089, 0x49421d05f02e814009f04e025811c08a, 0x4420ea05d02b815808a, 0x4520ea05d02b815808a, 0x12608b, 0x6401a00b0050024411c08c, 0x8701d80bc05802b414808c, 0x56827412208d, 0x2c415a08d, 0x3b415a08d, 0x67817c0a004f826812c08e, 0x8a41dc0be05802bc14c08e, 0x57827c12208f, 0x6782bc13e08f, 0x2bc14e08f, 0x3bc15e08f, 0x6082c4152091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300f90708280132093, 0x136093, 0x166093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x6701b80bc0500274134094, 0x6781bc0be050027c134096, 0x304172099, 0x10006f030417c0b8058027c13a09a, 0x8741f40be05e02ec16409a, 0x8841f40be05e02ec16409a, 0x8a01f40be05e02ec16409a, 0x8c41f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x7e83841ba09d, 0x70830414209f, 0x70837c19e09f, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x8b01e80ec07403941880a4, 0x39415a0a5, 0x17a0a5, 0x5b82bc1520a7, 0x7482c41520a7, 0x7382dc15e0a7, 0x3bc15e0a7, 0x3a41ce0a7, 0x3dc1ce0a7, 0x1a40ce883041620a9, 0x68f815c0ac, 0x3b41620ad, 0x30417a0ad, 0x7e83b419a0ad, 0x7e83b41ca0ad, 0x7e83c41da0ad, 0x1a6ece8830417a0ae, 0x7f83bc19e0af, 0x7883bc1ce0af, 0x7f83bc1ce0af, 0x1d60af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x3e010007883ac1a00b0, 0x3e010007883ac1d00b0, 0x3ec0f807b83981ac0b6, 0x4ce0b6, 0x1b50d9187e02000f907403601700b7, 0x3041720b7, 0xff04001fe0fa07c837817c0b7, 0x7f83dc1ce0b7, 0x17a0b9, 0x3e41820b9, 0x30417a0bb, 0x7f02000fd07d03d01b80bc, 0x7f02000fd07d03b01ca0bc, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03d81bc0be, 0x7283341920c5, 0x3a41ca0c5, 0x7c83841b20c9, 0x43a0f207883a81d20c9, 0x7883841a20cd, 0x7883b41ca0cd, 0x3ec0fe07c03dc1cc0d6, 0x3f810007e83e81d80dc, 0x1b7ed9183a81cc0e4, 0xda86c8c1cc0e4, 0x1d60e5, 0x1b7ed9183b41d20e6, 0x3bc1d20e7, 0x1d60e7, 0x3dc1de0e7, 0x1de0eb, 0x3f41f20f5, 0x37ae111, 0x37ae119, 0x43211b, 0x37ae11d, 0x37ae129, 0x37ae161, 0x37ae171, 0x37ae179, 0x40a17b, 0x42017b, 0x43017b, 0x37ae17d, 0x43818d, 0x44018f, 0x438191, 0x438199, 0x440199, 0x44a199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x43a19f, 0x44019f, 0x44819f, 0x45019f, 0x45a19f, 0x4401a7, 0x44a1a7, 0x4521a7, 0x4381a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4581c1, 0x4421cb, 0x4381cd, 0x4381e1, 0x4381f1, 0x4521f1, 0x4601f1, 0x44a1f7, 0x4601f7, 0x4601f9, 0x4421fd, 0x4601fd, 0x4581ff, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x33f99d1, 0x34d99d1, 0x347d9fd, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36a1b25, 0x36fdb53, 0x37adbab, 0x24a08003e41d00d806082f817a0a004f825811c08a, 0x21c080030417c0b0050026412c088, 0x1fa0fa07083601820be04f8264126061, 0x19f08003f41f40dc06082f81600a0, 0x1fa0e106f830413e09303d81840b203f, 0x1f80eb070830413e09303d81840b203f, 0xd7b6b1c2f810007d03a81d00c105f028013209304001f40e406a03081700b203c, 0x19fccd108742200ea06082f413e08f0450140082020, 0x21d075030417c0ba058828013e093, 0x1f80e1060827c13209303d81840b203f, 0x37adba90db03f81740b8053024c07e03a, 0x12804980e006002d014809803200a, 0xdebe9b01fc0fc07082bc14e09303d80fc078038018008003a019, 0x6b1b53421c070830417a0af04f824c0f603f, 0xd91ea6843817007e03bc1c20ba05c02c015e0a4050027c12608003e81ec07e03c01c00c004001d, 0x1a6c0d402e01600a605201c40d2067, 0x2000ff07d03b81c20be050027c134096, 0x6a684380e106082f415e0a604f824c0f603f]
def ts : List Step := [⟨0x353421c070830417a0af04f824c0f603f,49,0xc0014057401a8025007a05a001c00e202da016002d00a902d805a808f011c0150056c06600cb02d200b40a6804100c005440aa006900c40308053803400ca019002e805001b403fc070810401b00404037006d00d4035c062804c⟩, ⟨0xd7b6b1c33010007503a01c20c105f028013209304001f40f60760308170078038,18,0x2e00a3014c058806200a701ae031404c809a0140032805100cb023e048c0ad80cc⟩, ⟨0x6bdb58e09804981840b803c01c008003a019,13,0x1000e00740020020004e01a806b80c50232046c0ad80cc⟩, ⟨0x3647a9cd3687c02c00ee07403841ac0c105f02f416e0b2057829c13e09a04b022810007b02f017006c020,30,0x4b807301ec00cc037808d0212020c0ae010d00a803900a3013a026002e805f00a2013403fc03680f302d801b803500da014e023002c80d7⟩, ⟨0x1a9b0f806601dc0e106082f817a0af04f824c10007b03b017807803a01c00d804001d,61,0x1a002c006003d80bc017a005c05d813b00a605c402b004002a20534012002502e005bc01880c70168031807f806d009805380a7815502ae03240658118023a02140640159013203cc04d00a0019402880420087015205b0037006a01b4029c06100a80208056c06601560118016406b80c5⟩, ⟨0xd6387c035019807703841820be05e82bc13e09304001ec0ec05e02e00f007003601800b404001c,59,0x1ac0220093006e00340b3803b01bc008c0b8816f018e02d0063015a01fe0384036814e029e032c08e011d0246021406401590132026805000ca0144021004380a902d801b803500da014e0308054010402b60330046005901ae03140a8801000ac053401680d802aa055c06480f3⟩, ⟨0x4380ee070830417a0af04f824c0f603f,57,0x10b01ec025c0270077011001e403f01730080053401681720118021002c808700cc019c034005a015205b003480a20134018806100a700680194032005d00a0036806c006e00da01a806b80c5009805540ab80c901e6049c09b0143019602a0082011e02b603300ab016e⟩, ⟨0x36fdb23d646a6c3e017008003bc1d00e105802bc10007d03d81840ba030,15,0x43007a810f021603c404b804e00ee022003c807e01440268079809c⟩, ⟨0x6c8c33011807503a01c20c105f02f413e09304701f40f607501c00a404001c,27,0x24005808300460570062009801460088051009a0168030806d006e00d4035c062814e029e00400a6802d01b005540ab80c9⟩, ⟨0x1b23d646a6c3e010007503a01c20b003e81ec0da02d,9,0xf50216025c03b80450086026c051009a⟩, ⟨0x8701d00e106082f415e09f04981ec07e01c,68,0x400840018120003e059c005005f00a200d802d00fa00b202300ba80860026018c0bb8176006a00ec06f00690140032805100a700680194032005d00a003fc070806e00da01a806b80c5024e04d80a180cb0150041008c811c023c048c0ad80cc02ac05b805f80e502e80040020014d005a03600aa8157019203cc0260062⟩, ⟨0x4380e106082f415e09f04981ec07e01c,36,0x9e011404b80f40152021c042009602f001000a6802d01440268031006500a001a806b80c501b001300aa8157019203cc06580a8020804780ad80cc02ac05b804e0174⟩, ⟨0x6a6c3981ca0c806301de0e905802bc1580a004982000fa07b01e00c004001d,44,0x16a01d8040007a009a018c03a0097002a008807800f40210004800f00a9021e01d40148087006004480898084012c026806400a00194028803500d7018a032407980cb02360478091815b0198055804e00bf⟩, ⟨0x36fdb23d646a6f4da22c0b803fc1de0e805e82bc10007d03d81b4060029,24,0xe401bc026810700ee00fc06f807a0128043c03d809701e403c007a00a2020a038404c80f30134055c04e009b⟩, ⟨0x6eaf6fdb23d646a6f48022c0f806d82000ef074038417a0b205802bc1580a804b02000fa07b036810407e030,19,0x15c029805a015205ec01c8041008405dc034806201fe03cc026015502ae04780ad80e5⟩, ⟨0xd4d87c036c19807783a01c20c105e82bc14009303f81ec07e01d,46,0x12817002de05340ba8056011802140298059010e01a002d006901900308063003400ca019002e805001fe01b8036806a01ae03140ac80990134028006500a202aa055c06480f3019602a0082011e02b603300ab00e5⟩, ⟨0x21c070830417a0af04f824c0f603f,77,0x109013001bc045809502d601c803e8080009e013804a007b012e03c807800f401b802a40be817c01bc05e80bc813a028004c8098012f0174039405f809c02e80478054015b0198032c0ab016e028605080a08136024e049009300690184031801a006500c8014006d00ff01c20410075806e00da01a806b80c50132026805000ca014401840aa8157019203cc0310101⟩, ⟨0x10e84401820be05e82bc13e09304780e806c020,31,0x6000d0163029801ec0a6815400ac015c030008c00a6014802c80b40184031803500d7018a03fc030815502ae03240798101027002f405e00be⟩, ⟨0x19fccd104a02000f107703a01c20d006482e01600a605202801260300130044014009,12,0xa00f0012800001bc030c00301370256051407b014c⟩, ⟨0x70830417a0af04f824c0f603f,67,0x4280c0003601f401c004e80080118006400d801400fe020000c0163005a05300a9014d00820180008815102a801f00ab00cc013e02a402d017f023804600b300dc017c02fc05e00bd002e03400588138025c05f802600f300d2018805a00c20194028406700a20068014006d00ff01c20360080806e00da01a806b80c5⟩, ⟨0x10007f83e81c20be05d02b81580a004f826812c08a,6,0x59012f022c03400b600dc⟩, ⟨0x1b7ed91eb235361b70b804001d00e105f02e81600ae056028013e09a04b022810007d037018406002d,17,0x7d009c01ec02280db013c044006800f8022804440990144016404f009d8139⟩, ⟨0x6dfb6a3a6dcfe65d82000eb07082e01600a404981840b4058028813c04001d,24,0x15e02c009b803c028a00b807c0081013c01bc00c007d00e2006808c8157019a0560065808402b603300ab0154⟩, ⟨0x7583841820bd04f824c0f603f,77,0x9e01ee00700a180180158020803d8184010000cc0880161022202b801a00e1023a05300330031005a053407780d801ce0150029818300840124025806101180164042008700ce04780ad80a8020801b402800650140032805100ff00aa05540ab80cd02b0032c02d00a9030401b806d00a7016803300ab015400c003a40c080eb00c4040403500d7018a01a406100c6⟩, ⟨0x3841820bd04f824c0f603f,51,0x940b8016f025002c80c28031011802100428059010e01a002d00a9030400b40a680ef02aa055c06680a802b6056006600cb02ac055003000e9030201b808080d801d604100348062019002d006100a700680194032005d00d4035c06280da⟩, ⟨0x6bdb58f9a204c024c0c205c01e00e004001d,2,0x128170⟩, ⟨0xd6384001d40e106082f81780ba057027c12608003e81ec0ec06102d00f007403801b00b804001d,29,0xdd027e0590095012702de061c0a6815001f80124024006101b405540ab80c9010a03200ac80990134028006500a20108056c0660031⟩, ⟨0x6b1c2000ea070830415c09f04981fc0fa07b030816807e01d,58,0x8680e701f6015002980fc008e05400a68090030e03400b78139025e049c0a4014701a8034c06b018800d0012c02d00aa00d2018806380c2018c029c01a006500c8017403500d7018a03680c3015302aa055c06480cb010a03200ac80990134028006500a20108056c0660031⟩, ⟨0x358e10007503841820ae04f824c0fa07b030816807e01d,81,0x53015a0178074006c029a02d807001870094026c087816f001c018c08a80a5002a003c0110106008c0184009001e029602cc09a013a02520350014012e026404c4098012f02340340091012102d8037002f80a9031200c40348062015c02d006100c6014e00d0032806400ba01a806b80c5006403680c3015502ae0324065811b0246021406401590132026805000ca014402100ad80cc⟩, ⟨0x69bb3a226608003fc1f40ea07083041780b2057027c134096045021807e03a,26,0x7400ad01ba03f8029805b01f8041802f0061029604fc0598134027403500990131026004bc06800dc00d201a806b80da⟩, ⟨0x6eaf6a1b23d3767442000fa07503a01c20d606082f01640ae04f826812c08a043018407e03a,28,0x21a03ec073809000a8014c0680139025e05200a380d401ac018407e0049008e012c02d00a903160540034806a01ae03680a98092⟩, ⟨0xfa07082f81780bb059028013e09d04d0258128061,7,0x24406800cf025e04b006a00d3⟩, ⟨0x6eaf48022008003a81c20c105e02e815c09f04e824c0c203f,21,0xdd01f80590024012c0096016806780a901220370068013e025e01a406080c200d4035c06280da⟩, ⟨0x1ac708003a81c20c1057027c12607d03d81840b403f,55,0x2540130027012e029801280f5020003440a1802b0158023805c80b70170033c01600b2025a0638030818d005a05340c6018a010802140348062015c032006380b40182030806300a701ae031406d018602b2026404d00a0019402880aa81570192032c0ad80cc⟩, ⟨0x19d008003dc1cc0de06082f81780ad050027c12601c,20,0x1f2040001500d2016e02e0016002d015c031c0608032029a04b409781460260034006280c2⟩, ⟨0xd6384001f80ea070830415c09f04981ec0c203f,59,0x29802e00c402ca00940100022003c064008a80a5020c052c09480b201a804c8098012f029a03400c5816c01b802a40148087010c063c054006900c402b805a00c2018c029c01a006500ba01a806b80c501b4061804c809a01400328051015502ae0324065811b023e056c0660092⟩, ⟨0x7f02000fd07d03941780ad,2,0x8180ed⟩, ⟨0xd926b1f3440fd07083741820be04f824c0f606101e00e004001d,16,0x3a00a40100085004a061c0af008f0112032005380d7018a046c0ad80cc⟩, ⟨0x6a6f3441fc08003f41d40e106082b413e09303d818407e01d,37,0x3302c00228017807801a001dc04b815f01d803b8075010e032601a406100a700680194032005d00d4035c06280da0192056404c809a0140032805100cb023a056c0660156⟩, ⟨0x35379a211084001d40e106082e815c09f04981ec0c203f,14,0x6780d9005a06500590149025a031405a00c101b406180c88156⟩, ⟨0x1a9bcd104001d40e106082e815c09f04981ec0c203f,38,0x5680c001ce037402a005301f80120025805a015202ac06e00db01a002e809f0133024a04e4097819500c201a403100ae0184031803500d7018a03680c3015502ae03240660156⟩, ⟨0xd4de6882000ea070830415c09f04981ec0c203f,44,0x14c01700340117014802a4081016001b8064c068002d025e05280c680d401ac065803480c101840318053803400ca019002e806a01ae031406d018602b2026404d00a001940288065811f02b603300c88156⟩, ⟨0x6a6c2000ea070830415c09f04981ec0c203f,49,0xad01cc038c02980dd027204f409a80d401a6035403080fc0092011c025805a015206300c58150029a065c049006900c402b806380b40184031803500a701ae031406d01860132026805000ca0144054c0aa81570192032c0660156⟩, ⟨0x353610007503841820ae04f824c0f603f,53,0x3e0128029807f003a01fa041806e804600c2052c09f80b201a804c809780d001b802a407e004a00b403e802c808c0330047c08e015b0198032c0ab006900c402d006100c6014e0194028006a01ae031406d01860132026805000ca014405540ab80c9⟩]
def os : List (Nat × Nat) := [(366,0x353421c070830417a0af04f824c0f603f), (367,0xd7b6b1c33010007503a01c20c105f028013209304001f40f60760308170078038), (368,0x6bdb58e09804981840b803c01c008003a019), (369,0x3647a9cd3687c02c00ee07403841ac0c105f02f416e0b2057829c13e09a04b022810007b02f017006c020), (370,0x1a9b0f806601dc0e106082f817a0af04f824c10007b03b017807803a01c00d804001d), (371,0xd6387c035019807703841820be05e82bc13e09304001ec0ec05e02e00f007003601800b404001c), (372,0x4380ee070830417a0af04f824c0f603f), (373,0x36fdb23d646a6c3e017008003bc1d00e105802bc10007d03d81840ba030), (374,0x6c8c33011807503a01c20c105f02f413e09304701f40f607501c00a404001c), (375,0x1b23d646a6c3e010007503a01c20b003e81ec0da02d), (376,0x8701d00e106082f415e09f04981ec07e01c), (377,0x4380e106082f415e09f04981ec07e01c), (378,0x6a6c3981ca0c806301de0e905802bc1580a004982000fa07b01e00c004001d), (379,0x36fdb23d646a6f4da22c0b803fc1de0e805e82bc10007d03d81b4060029), (380,0x6eaf6fdb23d646a6f48022c0f806d82000ef074038417a0b205802bc1580a804b02000fa07b036810407e030), (381,0xd4d87c036c19807783a01c20c105e82bc14009303f81ec07e01d), (382,0x21c070830417a0af04f824c0f603f), (383,0x10e84401820be05e82bc13e09304780e806c020), (384,0x19fccd104a02000f107703a01c20d006482e01600a605202801260300130044014009), (385,0x70830417a0af04f824c0f603f), (386,0x10007f83e81c20be05d02b81580a004f826812c08a), (387,0x1b7ed91eb235361b70b804001d00e105f02e81600ae056028013e09a04b022810007d037018406002d), (388,0x6dfb6a3a6dcfe65d82000eb07082e01600a404981840b4058028813c04001d), (389,0x7583841820bd04f824c0f603f), (390,0x3841820bd04f824c0f603f), (391,0x6bdb58f9a204c024c0c205c01e00e004001d), (392,0xd6384001d40e106082f81780ba057027c12608003e81ec0ec06102d00f007403801b00b804001d), (393,0x6b1c2000ea070830415c09f04981fc0fa07b030816807e01d), (394,0x358e10007503841820ae04f824c0fa07b030816807e01d), (395,0x69bb3a226608003fc1f40ea07083041780b2057027c134096045021807e03a), (396,0x6eaf6a1b23d3767442000fa07503a01c20d606082f01640ae04f826812c08a043018407e03a), (397,0xfa07082f81780bb059028013e09d04d0258128061), (398,0x6eaf48022008003a81c20c105e02e815c09f04e824c0c203f), (399,0x1ac708003a81c20c1057027c12607d03d81840b403f), (400,0x19d008003dc1cc0de06082f81780ad050027c12601c), (401,0xd6384001f80ea070830415c09f04981ec0c203f), (402,0x7f02000fd07d03941780ad), (403,0xd926b1f3440fd07083741820be04f824c0f606101e00e004001d), (404,0x6a6f3441fc08003f41d40e106082b413e09303d818407e01d), (405,0x35379a211084001d40e106082e815c09f04981ec0c203f), (406,0x1a9bcd104001d40e106082e815c09f04981ec0c203f), (407,0xd4de6882000ea070830415c09f04981ec0c203f), (408,0x6a6c2000ea070830415c09f04981ec0c203f), (409,0x353610007503841820ae04f824c0f603f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 366 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2dd1680b305972cb1584ab65582a9153ca3e4f626f92d88fc47d23b91b48d0462230111c87a4271fd8fd47803be1d48d846c03531a10cc065e30b1850c246042c815009904c424511888a042a21410207f43e61f10e286a03281740aa850819e0ab02b8060010006 else (if page<2 then 0x43ca1c90a084b424a0b505082140ba044ff67f03e91f3cf9c7c93e39df0eec7753ad1d3ce507253921c88e3e7093829bc0dd66ea3731b74da46cc35c1a40d106873421a08cfc67a33a99cccb463a31698b0c5461b3079830c0a5fc2fd17d8be65f02f69760b8a5c4 else 0x5f62fa57ccbda5e9af2577cbbc5d52e6571eb825bc2dd96ceb4e5952b414d6a5e52d2929492a4551a2885438a19509a8093fc9fb4fd27b13d29e54f0a73938e9c14dca6d135e9924afa5752b29574ab254d2a494549b246d22290c47ca3d51e28ee4722339196882)) else (if page<4 then 0x7293915c7ce3871bb8d5c62e1770a384dc24e077033815c08e036f937b5bd4de56efb775ba2daa6cab64db1cd8c6c43611ae2d6c6ae3551a70d33696b47da26d09670b3659aecd566a334998ec91633b18d8c4c61630317d8bcc5d62e316189ec4c625312588ec22 else (if page<5 then 0x889c44221f107883441620910387e43de1e90f387943a61d10e787343961c10df86c435e1ab0d4869c3221870bc854428613f09c84dc23a0eb0187ff3fddfe2fe47e43e9df2ef957c93e45f14f847c0bd89e80f0777f3b95dbceb3750b9e5ce0e6d73539a5cb6e53 else 0x24b325892bc95a4ab24a92448fa47b23c91dc8e246f235918c8ae44f2078e0c6f63731b68d546a634f1a58d2468233d19d8ce46663311968c5c61a30517a8ba45c62dd16c8b4c54625b128))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4546 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4546 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4546 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4546 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4546 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 28, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4546 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 348) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg348 : ∀ k : Fin 18, 4599 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 4698 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (348+k.val)-4599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 366) : 4599 ≤ seedRef (i) ∧ seedRef (i) < 4698 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4599) := by
  have h := origin2Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4599 ≤ i) (hi : i < 4698) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4599) := by
  simpa only [show 4599+(i-4599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4698, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs348 : i < 348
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 44 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 44, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3]
  by_cases h : i<4698
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4698 < 44 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4698) hj
    change Sat f (wantedMask (i-4698))
    rw [q]
    exact outGood f good _ hj
