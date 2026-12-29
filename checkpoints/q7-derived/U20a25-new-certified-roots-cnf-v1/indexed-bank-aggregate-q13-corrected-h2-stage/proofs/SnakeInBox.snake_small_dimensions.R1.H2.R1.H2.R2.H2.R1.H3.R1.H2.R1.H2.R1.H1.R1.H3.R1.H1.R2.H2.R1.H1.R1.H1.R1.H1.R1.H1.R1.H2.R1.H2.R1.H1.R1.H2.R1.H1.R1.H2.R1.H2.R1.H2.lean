import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

namespace U25Split13
open Q7Rup
def ws : List Nat := [0x32f0090008002800c004, 0x92c00c004, 0x652000c004, 0x6eab2ec07201d00b8058004, 0x10e004, 0x6520114004, 0xe005, 0x85408802400a0030010005, 0x6f5c08802400a0030010005, 0x34012005, 0xc8044012005, 0x148044012005, 0x248044012005, 0x248064012005, 0x2480a4012005, 0xe804401a005, 0x26804401a005, 0x11401a005, 0x2300580208064022005, 0x23805c0208074022005, 0x4a00700300148098022005, 0x26005, 0x11402a005, 0x2500300148098032005, 0x25006701800a4032005, 0xcd104601300580248104040005, 0xa404a005, 0x4a00ce04901c00dc052005, 0x26812408a005, 0x32812408a005, 0x2a813408a005, 0x32813408a005, 0x32815408a005, 0x37ae079030815409a005, 0x65d8280110087030012004101e00e006002000f0030010006, 0x248064012007, 0x2480a4012007, 0x4600b00380100064028007, 0x4400a00200088038018008, 0x4400a00300088038018008, 0x4400a00300100044018008, 0x5200d00580248118088008, 0x5200d00580280124088008, 0x248064022009, 0x112009, 0x40a06a01d00b805800a, 0x7600b, 0x4700b603c010007402800c, 0x4700b803c010007402800c, 0xa603300d8050026812808800c, 0xa603300d805c026812808800c, 0xa603300d805c028013408800c, 0x27807c02200f, 0x11e00f, 0x4c00e003101700b0050010, 0x65d8120010, 0x108074032011, 0x10807c032011, 0x208084032011, 0x20808403a011, 0x20808403e011, 0x2080c4042011, 0x2080c405a011, 0x2080c405e011, 0x1a6c02080e8062011, 0x288134092011, 0x308144092011, 0x388144092011, 0x3881840a2011, 0x40a07202d01580a8012, 0x42a07202d01580a8012, 0x6f5c0e803c01c00c8048014, 0x6f5c0e805c02c0154088014, 0xea015, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x20808403e019, 0xce80184042019, 0x104072019, 0x49601a, 0x337597704d807803801b, 0xec06601b, 0xf407601b, 0x1740b601b, 0x17c0b601b, 0xce8092c03c01c, 0x668813801c, 0x20808403e01d, 0x3340da04d821c03e01d, 0x92c03e01d, 0x10407a01d, 0xce8092846210006082dc1600a004e024410e01e, 0xcdd668c13c01e, 0x674013c01e, 0x2080fc06e01f, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0x50018008002080f8060020, 0xb002000c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x608104062021, 0x142021, 0x8240e806c0340194088024, 0x8440e806c0340194088024, 0xea025, 0x34019d105602a0058028, 0x19fe05602a0058028, 0xcff6744150028, 0xd376744150028, 0x104072029, 0x1e4072029, 0x3c81a4092029, 0x1a6ece880e805c02c, 0xcff674415802c, 0xd6566ec1d602c, 0x5e02d, 0x7602d, 0xd602d, 0x15a02d, 0x66ec1d602d, 0x34859fd05b02b806c02e, 0xd2167fc15c02e, 0x2080fc06e02f, 0x7602f, 0xd602f, 0x5c010007103701b00a0030, 0x60810407a031, 0x60810407e031, 0x608204082031, 0x8300be05b01f00f0076032, 0xec06e033, 0xd2167fc16c036, 0x4ce036, 0x104072037, 0x1e4072037, 0x5b81dc07e037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0x1e4082039, 0x1a6c06002e808003a, 0xd37674411603a, 0xd37690417403a, 0xd65690c17403a, 0x92c0b603b, 0xd603b, 0xd21674411603b, 0x674049603b, 0x1f408203d, 0x4081fc08203f, 0x17e03f, 0xd376744180040, 0x494040, 0x5f010007d03601940b8041, 0x4081c40c2041, 0x4081e40e2041, 0x4081f40f2041, 0x5200d0058028012408c044, 0x288134092045, 0x328134092045, 0x1d40aa045, 0x1d40ca045, 0x18a045, 0x33813c092047, 0x18e047, 0xd4e69b4190048, 0x38814409e049, 0x3881840a2049, 0x3c81840b2049, 0x3881a40ce049, 0x3c81c40d2049, 0x1ca06d033019604a, 0x28813c09a04b, 0x2d813c09a04b, 0x14a065016809c04b, 0x19604b, 0x3595a9b067033009c04c, 0x3591a9b070834409c04c, 0xe603b01a00cd065031011804c, 0xd646a6c19804c, 0xd656a7419804c, 0x3081740aa04d, 0x3e81840ba04d, 0x3881b40ca04d, 0x3e81b40ca04d, 0xe703b81a00cf065031811c04e, 0xd646a6c19c04e, 0xd656a7419c04e, 0x6b1819c04e, 0x30817c0ae04f, 0xb0038010006102f01700b0050, 0x5c010007103701b00d0050, 0x1a2051, 0x1b24d6481680ac054, 0x35f1ac906b03500ac054, 0xb6055, 0x3e81840ba055, 0x1d40ba055, 0xd7a6b1c1ac056, 0xd7b6b241ac056, 0x3c81840b2057, 0xb6057, 0x2f008003c81d80d0058, 0x1b2059, 0xd926bdc1b405a, 0x17c0ba05b, 0x1af6d6383581a805b, 0x1b605b, 0x674049605b, 0x1bab07e02000d605c, 0x1ba05d, 0xf004001c20de06e0340140060, 0xf004001c20de06e03601a0060, 0x69bc1c0060, 0xd916b1c1c0060, 0xd926b241c0060, 0x998494060, 0x4081f40f2061, 0x20903901a80cc064, 0x21103901a80cc064, 0x21403901a80cc064, 0x21803901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0xda86c8c1c8064, 0xd6065, 0x1f40ea065, 0x36fdb2307503981c8066, 0xd6067, 0x1ce067, 0xdbf6d441d406a, 0x6d4c1d406a, 0xda06b, 0xde06b, 0xf606b, 0x1d606b, 0xdbe6c841e0070, 0xdbe6d3c1e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0x6eab592072, 0x6ea3642072, 0x6eab646072, 0xf6073, 0x6eab58e073, 0x1f40f2075, 0x6b241f0078, 0xdd56c841f0078, 0xdeb6ea41f807c, 0x6eac1f807c, 0x6eac1fc07e, 0x1188248114086, 0x6520114086, 0xc8038419e0b00500244110087, 0x548244112087, 0x31c112087, 0x6401a00b00500244118087, 0x57824411e087, 0x67824411e087, 0x6601b00b80500264128087, 0x6b82dc12e087, 0x6a01d00b805802a4148087, 0x7382bc14e087, 0x7382dc14e087, 0x6b833c18e087, 0x7201d00d80680324188088, 0x11a08b, 0x11e08b, 0x13608b, 0x15a08b, 0x15e08b, 0x17608b, 0x1d608b, 0x6401a00b0050024411c08c, 0x6701780a004e826812808c, 0x6701b80bc050027412808c, 0x8841d80bc05802b414808c, 0x18c056027012008d, 0x4e826c12a08d, 0x6e833413a08d, 0x2b414a08d, 0x6781bc0be050027c12c08e, 0x8741dc0be05802bc14c08e, 0x8c41dc0be05802bc14c08e, 0x508274132091, 0x50827c132091, 0x70828413a091, 0x70828413e091, 0x6082c4152091, 0x7882c415e091, 0x70834419a091, 0x70834419e091, 0x7883841a2091, 0x4420f206d03581a8092, 0x65db292092, 0x136093, 0x6701b80bc0500274134094, 0x8941e80bc05c02c8148094, 0x8c01e80dc06c0354188094, 0x354132095, 0x35413a095, 0x3641aa095, 0xdb03d817c0b805b82c814c096, 0x6c8354192099, 0x6c835c192099, 0x49609a, 0x3340da05d027813809b, 0x3741b609b, 0x37c1b609b, 0x7701c00dd06d035019809c, 0x2f415a09d, 0x7781fc0df06d035819c09e, 0x6082fc16e09f, 0x70837c1ae09f, 0x7f83841be09f, 0x8841e80ec07403941880a4, 0x3941520a5, 0x1ea0a5, 0x8941ec0ee074039c18c0a6, 0x8a41ec0ee074039c18c0a6, 0x7882c415a0a9, 0x7882c415e0a9, 0x7883041620a9, 0x3041720a9, 0x7883a41ca0a9, 0x7883a41ce0a9, 0x7c83c41d20a9, 0xd20674415c0ac, 0x15e0ad, 0x3b41620ad, 0x1760ad, 0x3f417a0ad, 0x7883b419a0ad, 0x7e83b41ca0ad, 0x1d60ad, 0x7e83c41da0ad, 0x7883bc1ce0af, 0x1d60af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01a00b0, 0x4ce0b6, 0x3041720b7, 0x7b839c1ae0b7, 0x7f83dc1ce0b7, 0x7e02000f907a03a01b00b8, 0x1d60bb, 0x67404960bb, 0x7f02000fd07a03b01b80bc, 0x7f82000ff07d03d81bc0be, 0x7f83ec1be0bf, 0x4940c0, 0x8083c41c20c1, 0x7201d00d8068032418c0c4, 0x1c406a03301900c5, 0x3641aa0c5, 0x78834419a0c9, 0x78834419e0c9, 0x7083641a20c9, 0x7883841a20c9, 0x7883a41ca0c9, 0x7883a41ce0c9, 0x1d60cb, 0x27e133092c1f40cc, 0x78834419e0cd, 0x7883841a20cd, 0x7083741aa0cd, 0x4fe0ce, 0x7883bc1ce0cf, 0x7c02000f107703b01d00d0, 0x1b22d6383681ac0d4, 0xd7b6b241ac0d4, 0x3d41b20d5, 0x7e83841ba0d5, 0x3645ac707c83841b40d9, 0x9984940e0, 0xda76c841cc0e4, 0x1d60e5, 0x7e83c41da0e5, 0x1e60e5, 0x1d60e7, 0x7f83c41de0e7, 0x1e60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x69bb3a20eb, 0x34d80eb, 0x1ee0f3, 0x1f60f3, 0x40a10f, 0x408111, 0x422111, 0x408119, 0x410119, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x41211d, 0x422129, 0x428129, 0x432131, 0x428141, 0x37ae141, 0x410149, 0x422149, 0x37ae149, 0x41214d, 0x418161, 0x37ae161, 0x428179, 0x41217d, 0x438191, 0x440191, 0x448191, 0x462199, 0x46219b, 0x4621a9, 0x4381cd, 0x4421cd, 0x43a1cf, 0x4421dd, 0x4401f1, 0x4481f1, 0x4601f1, 0x44a1f9, 0x4421fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x33f99d1, 0x34d99d1, 0x3485a01, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x3755a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3645af7, 0x3649af9, 0x36a1b25, 0x36f9b51, 0x37adbab, 0x36460f807501e00e406a, 0x6eab58e093, 0x1a6ed1f8300174040, 0x4a00d003801800a404c005, 0x1b7ed9183a81cc0e4, 0xcdd092c17605b, 0xcdd65dc4960bb, 0x5200d0058028012408c005, 0xce80184042011, 0x1acacdd8300158040, 0x7e01fa0f907b03601820b8, 0x1bd7ce8092c0b805802a806401a005, 0x6d4b6460ea03901a80cc064, 0x4400a0030010004401c005, 0x34dc0ba05702b0150028, 0x25006802080a4022005, 0x36460ea03c81d40d4066, 0x69bb3a200b, 0x34dd9fd05d02d815c036, 0x1a6e05d02b815800b, 0x3f41e20eb070834019a0b0, 0x5200d00580278124088008, 0xce807341e20eb070834019a0b00500244110087, 0x23106802c01520a004c8244110087, 0x19d0cd10384142091, 0x3e0119075838412206802c014409e049, 0x1ac8d4d87301d80dc068032818804c, 0x2320eb06401a00b4058, 0x8c83ac122068030816c0b0049, 0x22505c02dc1600a90500264110087, 0x8c83ac1a00c804881a00b0047]
def ts : List Step := [⟨0x4641d60c804881a00b0050,48,0x6202e800480e103b40298058001c01e002f405b0127024c04940f181cc033806380cd019002f806f40be8180000a04a40d801b1030c06e80e30113038603c40c280d903c2078005401bc01e603d407b81c4032406ec0dc0187⟩, ⟨0x4641d60e106082dc12206802c0144092009,35,0x2f408001de034606b40f101dc024601300e9800d001c00b00a8815402bc03cc07b800501fe04a40d801c6037606e00c3811303ba06c40c301ba038806480ad00c3⟩, ⟨0x1af6d646a6c1dc0ec07083401940c40580280122088043816c09c04c,14,0x6881720216077c05e01a8035206880d08100020a02f40dd80b6⟩, ⟨0x2320eb06402440d0058,80,0xb000bc02e0057012e046807d80b503be07640ed8164035a03bc0ef00a903cc048c08081d30036037805b0011002c007405080a5005207940f180c303c8021c0ac808603ba036c06c81e1032606380ca019a032003b80a8815402bc060c0c2016e01e806f40788185000a03fc09481b00362071808981c001ea02a00de00f301ee06ec0dc01870136058c06981e0030c06e80e20192⟩, ⟨0x5e00fa0790340160082038,3,0x23004f80f8⟩, ⟨0x9282320eb07083681a006802c0144092011,59,0x5000ae8108029205e807d01e8035c069807d81ac035a07640ac0087028a059004300ef016c036c02180410084067c0c88183030803d00de80f301e2061407a80f701fe05180e981d4000a04a40d801b1030c07180dd81b8030e044c0ca0190013605500dd01c4032405780a88163⟩, ⟨0x6b235361cc0c603b01a00ca06202b012004c,5,0x118023402d40ef80b6⟩, ⟨0x1ac8d4de68839811c07603401940c40260104022005,7,0x15c009811a01aa02d40ef80b6⟩, ⟨0x49411907583841b40d00340160092011,45,0x3d004c009c01a80bc0352069c0f580bd014c037800e0011003a0294053802a039807a40c9818e033406300c800ee030606100b700f301ee026c0060005025206c00d88186037407180dd81b8030e07100c90113⟩, ⟨0x24a08c83ac1c20da0340160092011,28,0x14c02d006f001c003a00a80e600c303d806680c800ee01e603dc0060005025206c00d88186037407180dd81b8030e07100c90113⟩, ⟨0x11907583200d0058,55,0x2100418065005a02000408082007e00f801400110054021802101cd02f603640f6800c006e079c0b1809b01a603480f000a80378001407a80f3025203dc0e301b0037606c40dc01d8030c061c089815e02a80544077018d033406300c8019d031e06e80e20192⟩, ⟨0x12505801c006102d81600a0031,7,0x340032806400cc020804d8163⟩, ⟨0x5e0100079034019c0b0037,2,0x66808a⟩, ⟨0x69bb3a208b,3,0x25404801b7⟩, ⟨0x2000f407883b01d00e506803101820a9,5,0x1ab02ac04f80a2813f⟩, ⟨0x6d436420f107482a40cc064,3,0x3840a38148⟩, ⟨0x1a40ce883c41620a9,3,0x5280a18144⟩, ⟨0x34dc24b07882c415205b,6,0x4881f40126072806981b3⟩, ⟨0x1a6ed1f892c180040,3,0x57c0e3809a⟩, ⟨0xd3765dc2500a804c019c060005,7,0x1b800c01b1009606c00d901b3⟩, ⟨0x1a6c08c03001740980480160074005,7,0x4801b804c036006c404781b5⟩, ⟨0x3880f107083641a20c5,4,0x2cc05c40b50167⟩, ⟨0x46211906d03581a80c004e0260120072,37,0x220080016402d800f009e002801d0037011e015c02601b002be02580d881b5037006ec0bb00f5032e06300c501c4032206400c68192034a001800200fe021e04a809a0163⟩, ⟨0xdd587f82000f3070830013e04101e00e0060020,11,0x58409e80fd013002640308060031006240cc01c4⟩, ⟨0xa401c40ce058028013c092044,3,0x28005300ac⟩, ⟨0x5c00f20710358140092041,5,0xc2013c02b407580ec⟩, ⟨0x66e84960e10508260030010,9,0x5a009401740908122006e013002581b2⟩, ⟨0x99c0ee03f,3,0x2240ac8086⟩, ⟨0x10e83c41dc0be0578298122087,3,0x4740920104⟩, ⟨0x6701b80d505e028013a08c,2,0x8b012f⟩, ⟨0x7f02000fd07a03c41b80ad,3,0x5800a9014e⟩, ⟨0xe503681980cb,2,0x5700b2⟩, ⟨0xef03ec1be0da06b033817e09e,2,0x9d0162⟩, ⟨0x3a81c80d406602d015808a012,4,0x8c037c05180a4⟩, ⟨0x36460f807501ec0ea066,4,0x3aa071407b00ed⟩, ⟨0x14c0a503300d805c02d013408800c,5,0xaf016202c80198032⟩, ⟨0x11283d81e20e8073831815e087,3,0x5040848153⟩, ⟨0xf804001e20ec074039c19e0cd,3,0x5d40b80174⟩, ⟨0x8842000fd07a03c41c00da06a033015a09c,4,0x40404e00d781aa⟩, ⟨0x1bd7ce8092c0ea05802a8064010005,6,0xe80008009201a805180c8⟩, ⟨0x1a42ce882b815806b,4,0xf601cc03f0077⟩, ⟨0x34859d105702b0150028,5,0x7b00ea01b403581b6⟩, ⟨0x1a6ece882e815c0ac,7,0x1ec039807d00ec02440db814a⟩, ⟨0x6b2b3760eb,2,0x3c8074⟩, ⟨0x35959d107582a0074028,5,0x92041a05780aa0151⟩, ⟨0x1d80d005e02c015a0a40500244118087,3,0x6880818117⟩, ⟨0xdeb81d00c205802a8134088014,2,0x5c0048⟩, ⟨0xdd485241f806c0340194088024,5,0xe500d003ec0cc819b⟩, ⟨0x6d436460ed05681f00e4064,4,0x2a003f007180f5⟩, ⟨0x19e070835c1820b7050027c12c08e,3,0x47009d813c⟩, ⟨0xdb039c1ae0be05c02dc164087,4,0x2620428083815b⟩, ⟨0x20904001f40e406c03501980b8041,3,0x27006e81a0⟩, ⟨0x17804001fc0fa07902480e006e029,4,0x11a022c07c0071⟩, ⟨0x10881f40e80680328134092024,3,0x1a405d80a2⟩, ⟨0x375407201700b0016004,6,0xd801b10006075801701ba⟩, ⟨0x67019a0bc0500274134094,3,0x46808a812b⟩, ⟨0x1a6e07582e8150028,3,0x74c0aa0151⟩, ⟨0x3901c00cc06401d80c4050010,6,0xcb00e0006c025003e8076⟩, ⟨0x1acace8822c0d603a,5,0x20c012404400890111⟩, ⟨0x6dfb6461f008003fc1fa0f107503a01a00b0,5,0x1c9030205f80ab8156⟩, ⟨0x3200d0058028012208b,3,0x450087010d⟩, ⟨0x11883fc1e20be05802bc14c08e,2,0xaa811e⟩, ⟨0x8e03040b8041018807402800c,3,0xc00330080⟩, ⟨0x1ac90fc03f41ec0c105c01840b2049,4,0x1f2073c05580ce⟩, ⟨0x5e010007903a01a00b0041,2,0x47008c⟩, ⟨0x6681b40ba050826c132091,3,0x4d4090011f⟩, ⟨0x65e012004900c8028012004,3,0x158023⟩, ⟨0x5c00e206b0308124082030,5,0x7f0154027407580ec⟩, ⟨0x5c00e206b0308104060011,5,0x7f0088027407580ec⟩, ⟨0x19bacbb850018008002080dc060020,9,0x5100b6017c030806200a004d00b18087⟩, ⟨0x19bacbb850018008002080dc060011,7,0x14401d803c0452014009a0163⟩, ⟨0xa0030010004101b80c003e011,3,0x18802f803c⟩, ⟨0xdbf6c8c1e60ea,3,0x7240c1017f⟩, ⟨0xda96c8c1e606b,5,0xe201ce03900bf8182⟩, ⟨0x19d00f004001c20de06e0340042019,3,0x3580270067⟩, ⟨0x4a00f206801800a404c005,2,0x3801c8⟩, ⟨0x1babd656a741e20ed05682000d6061,6,0x5c80d401f802dc0a9014f⟩, ⟨0x6dfb6460f107503a4192066,3,0x3980b6016d⟩, ⟨0x33a194808c02600c20580248104070014,6,0x100250032013802601b1⟩, ⟨0x1aca054022c0d6028,9,0x7b00d8024808801120222025003b807e⟩, ⟨0x1fa0f407083601aa0c405c0280132087,5,0x1a4025a04180bc812e⟩, ⟨0xb0038010006102d81600a001b,3,0x30402a8054⟩, ⟨0x1a42ce882d80d6036,7,0x1cc0a5808500f401dc03f01b4⟩, ⟨0x1b24d6483681ac0d4,6,0x6280cc018c033c0bb81c1⟩, ⟨0x35959771258300176040,3,0x7380e5814d⟩, ⟨0x1258124052009,3,0x40070024⟩, ⟨0x6f5c0e803b01c0090036014,3,0x11c0290053⟩, ⟨0xf004001c20db06c0340136060,3,0x35c09b0137⟩, ⟨0x7201d00d80680324188087,3,0x4080860165⟩, ⟨0x11483fc1dc0e8073831816e087,3,0x5080ae010a⟩, ⟨0x26607d03c41a20c9,6,0xb7817302f605a40b58168⟩, ⟨0x19d01258084032011,3,0x15801c0039⟩, ⟨0xd37674416c0ae056810407e03a,6,0x3e01d700e406d003c014d⟩, ⟨0x34859d105b02a00f2039,4,0xda02140380088⟩, ⟨0x6c935360f8070033819807202d015809c005,9,0x210388031006d00f901e602f405981bf⟩, ⟨0x2c00e004001f40f206102b814009e04d,4,0x182030006580b9⟩, ⟨0x8841e40da06c8324132092,3,0x4a00990133⟩, ⟨0x11283d01700b2056827413608d,4,0x258046c08c8139⟩, ⟨0x7c02000f107703a01a00ad,3,0x5300ab8175⟩, ⟨0x8941b20d505e02e01640a4,3,0x4b00bc0130⟩, ⟨0x3901a80cc05a02b013408a005,5,0x4601be007800f8015⟩, ⟨0xd6483f01f00e707001c80d405a02c0158028005,19,0x31c024002001f807100e881d50188036807c80f3037c03a007501c201d203c80c10180⟩, ⟨0x33a009e04c02400b00500278134082005,13,0x18c004c064000800340014004801b804d009806c002f01b1⟩, ⟨0x6f5b753b2107e03e0102041,4,0x13e03e807d81c4⟩, ⟨0x19a4094026012004101800a404c005,5,0x370096005000b806f⟩, ⟨0x1af406b03380e405a02b01500a0030010007c022005,7,0x74801a018b017e01140648015⟩, ⟨0x4401c00c005202600a0044018005,5,0x7032a002c00a001a⟩, ⟨0x6bdb595a6f07e03e01c00d606703300a0020,16,0xc6030006e00cb033c032807c80b901f8071005f00b7037803600dd01b9⟩]
def os : List (Nat × Nat) := [(484,0x4641d60c804881a00b0050), (485,0x4641d60e106082dc12206802c0144092009), (486,0x1af6d646a6c1dc0ec07083401940c40580280122088043816c09c04c), (487,0x2320eb06402440d0058), (488,0x5e00fa0790340160082038), (489,0x9282320eb07083681a006802c0144092011), (490,0x6b235361cc0c603b01a00ca06202b012004c), (491,0x1ac8d4de68839811c07603401940c40260104022005), (492,0x49411907583841b40d00340160092011), (493,0x24a08c83ac1c20da0340160092011), (494,0x11907583200d0058), (495,0x12505801c006102d81600a0031), (496,0x5e0100079034019c0b0037), (497,0x69bb3a208b), (498,0x2000f407883b01d00e506803101820a9), (499,0x6d436420f107482a40cc064), (500,0x1a40ce883c41620a9), (501,0x34dc24b07882c415205b), (502,0x1a6ed1f892c180040), (503,0xd3765dc2500a804c019c060005), (504,0x1a6c08c03001740980480160074005), (505,0x3880f107083641a20c5), (506,0x46211906d03581a80c004e0260120072), (507,0xdd587f82000f3070830013e04101e00e0060020), (508,0xa401c40ce058028013c092044), (509,0x5c00f20710358140092041), (510,0x66e84960e10508260030010), (511,0x99c0ee03f), (512,0x10e83c41dc0be0578298122087), (513,0x6701b80d505e028013a08c), (514,0x7f02000fd07a03c41b80ad), (515,0xe503681980cb), (516,0xef03ec1be0da06b033817e09e), (517,0x3a81c80d406602d015808a012), (518,0x36460f807501ec0ea066), (519,0x14c0a503300d805c02d013408800c), (520,0x11283d81e20e8073831815e087), (521,0xf804001e20ec074039c19e0cd), (522,0x8842000fd07a03c41c00da06a033015a09c), (523,0x1bd7ce8092c0ea05802a8064010005), (524,0x1a42ce882b815806b), (525,0x34859d105702b0150028), (526,0x1a6ece882e815c0ac), (527,0x6b2b3760eb), (528,0x35959d107582a0074028), (529,0x1d80d005e02c015a0a40500244118087), (530,0xdeb81d00c205802a8134088014), (531,0xdd485241f806c0340194088024), (532,0x6d436460ed05681f00e4064), (533,0x19e070835c1820b7050027c12c08e), (534,0xdb039c1ae0be05c02dc164087), (535,0x20904001f40e406c03501980b8041), (536,0x17804001fc0fa07902480e006e029), (537,0x10881f40e80680328134092024), (538,0x375407201700b0016004), (539,0x67019a0bc0500274134094), (540,0x1a6e07582e8150028), (541,0x3901c00cc06401d80c4050010), (542,0x1acace8822c0d603a), (543,0x6dfb6461f008003fc1fa0f107503a01a00b0), (544,0x3200d0058028012208b), (545,0x11883fc1e20be05802bc14c08e), (546,0x8e03040b8041018807402800c), (547,0x1ac90fc03f41ec0c105c01840b2049), (548,0x5e010007903a01a00b0041), (549,0x6681b40ba050826c132091), (550,0x65e012004900c8028012004), (551,0x5c00e206b0308124082030), (552,0x5c00e206b0308104060011), (553,0x19bacbb850018008002080dc060020), (554,0x19bacbb850018008002080dc060011), (555,0xa0030010004101b80c003e011), (556,0xdbf6c8c1e60ea), (557,0xda96c8c1e606b), (558,0x19d00f004001c20de06e0340042019), (559,0x4a00f206801800a404c005), (560,0x1babd656a741e20ed05682000d6061), (561,0x6dfb6460f107503a4192066), (562,0x33a194808c02600c20580248104070014), (563,0x1aca054022c0d6028), (564,0x1fa0f407083601aa0c405c0280132087), (565,0xb0038010006102d81600a001b), (566,0x1a42ce882d80d6036), (567,0x1b24d6483681ac0d4), (568,0x35959771258300176040), (569,0x1258124052009), (570,0x6f5c0e803b01c0090036014), (571,0xf004001c20db06c0340136060), (572,0x7201d00d80680324188087), (573,0x11483fc1dc0e8073831816e087), (574,0x26607d03c41a20c9), (575,0x19d01258084032011), (576,0xd37674416c0ae056810407e03a), (577,0x34859d105b02a00f2039), (578,0x6c935360f8070033819807202d015809c005), (579,0x2c00e004001f40f206102b814009e04d), (580,0x8841e40da06c8324132092), (581,0x11283d01700b2056827413608d), (582,0x7c02000f107703a01a00ad), (583,0x8941b20d505e02e01640a4), (584,0x3901a80cc05a02b013408a005), (585,0xd6483f01f00e707001c80d405a02c0158028005), (586,0x33a009e04c02400b00500278134082005), (587,0x6f5b753b2107e03e0102041), (588,0x19a4094026012004101800a404c005), (589,0x1af406b03380e405a02b01500a0030010007c022005), (590,0x4401c00c005202600a0044018005), (591,0x6bdb595a6f07e03e01c00d606703300a0020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 484 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x12a894848824011d88e046c23511a08884281f10d906c035e19e0ce86382fe17d0ad854029c11608984481ee0e907382f41720b505a02cc1640b0055028c14209804802040ec06f034819c0b6052028011808804102000fc07c029013808003e01e00d8030016001 else 0x29a94a8a4051e28c142ca0e50628193d09d24e8271933c9804bc25d929094647d23e111085e42d21290288044011ff8fd07e03ef1e78f147863bc1d08e707363991cc0df46d43691b18d8869834718e0c4c61a3051818bc056229e14a09d04e0267130097c4ba258) else (if page<3 then 0x37f9bf8dfa6f83709b80dba6d93671b34d8e6c135f9af8d6e6b33591ab8d546a83511a5cd2868d34119b8cd26683329958ca864a31b98d0c5a62a3121884c0a5fc2f49780bb05d32e8972cb945c82e016d4b645ae2c9163cb0c5802bf95f4af455e2a89510a8253e else 0x46723351808bc45da26513088d44221f50f487943c21d90ea86643221550a084d426212909282e413a06902a80f4029ff4ff87fa3fc9fe0fec7e13ee9f64fb07d73e99f44f607a23d01e78f3a7943c99e24ef476e3b59d98eca7583ab9d58e787393999c78e3a707)) else (if page<6 then (if page<5 then 0x5b2ad59672b35595ac8961eb07580ac015daaec56b2b55544a99549aa3d504a7853aa9a54c6a5e52ca95d4aaa4c52328f9478a3751b2825408a014f827bd3ce9dc4e9a73d3969c94e3a7153889c34e026f137697f4ad25452a094749fa4c523491948aa44920e8f6 else 0x6a93541a9ed4869db451a04d0067b33d19ccce366c3335996cc86633309966cb1654329994aca364231c98dcc64631b1598a2c43620b0fd856c25610b06d830bf95fc2fdd7debee5f62f557a8bd25e72f2d790bc75e12ee976cbb45d82e95740b9a5caade56f0b71) else (if page<7 then 0x7b9bdc5edef6c7b5bda9ed2f677b33d91ec0f5f7af3d6deb4f587a23ce5e60f2d7963c21deaef0777baf9d40e9a7463a2dd14e6572db8ddc66e0e703380dc02df36f8b77dbaedd66dd36c9b60daf6d736b5b58da26cfb665b02d806b835b5ad6d6a6b4b571ab4d59 else 0x9a94d4269b340996cc565fb2fa97ccbde5ed26c92e475a3530f5845c17e0b905082740fe051026811406e0270117f9bfc1fdaf847bfbdf1ef0f77))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 3973 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 3973 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg448 : ∀ k : Fin 5, 0 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 3973 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (448+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 453) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
  by_cases hh256 : i<256
  · by_cases hh128 : i<128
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
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hh384 : i<384
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hh448 : i<448
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · have h := origin0Pg448 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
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
theorem origin1Pg453 : ∀ k : Fin 3, 3973 ≤ seedRef (453+k.val) ∧ seedRef (453+k.val) < 4104 ∧ seedMask (453+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (453+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 453 ≤ i) (hi : i < 456) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg453 ⟨i-453,by omega⟩
  rw [show 453+(i-453)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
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
theorem origin2Pg456 : ∀ k : Fin 12, 4104 ≤ seedRef (456+k.val) ∧ seedRef (456+k.val) < 4257 ∧ seedMask (456+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (456+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 456 ≤ i) (hi : i < 468) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg456 ⟨i-456,by omega⟩
  rw [show 456+(i-456)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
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
theorem origin4Pg468 : ∀ k : Fin 1, 4340 ≤ seedRef (468+k.val) ∧ seedRef (468+k.val) < 4414 ∧ seedMask (468+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (468+k.val)-4340) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 468 ≤ i) (hi : i < 469) : 4340 ≤ seedRef (i) ∧ seedRef (i) < 4414 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4340) := by
  have h := origin4Pg468 ⟨i-468,by omega⟩
  rw [show 468+(i-468)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4340 ≤ i) (hi : i < 4414) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4340) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4340+(i-4340)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4340) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg469 : ∀ k : Fin 2, 4499 ≤ seedRef (469+k.val) ∧ seedRef (469+k.val) < 4570 ∧ seedMask (469+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (469+k.val)-4499) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 469 ≤ i) (hi : i < 471) : 4499 ≤ seedRef (i) ∧ seedRef (i) < 4570 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-4499) := by
  have h := origin6Pg469 ⟨i-469,by omega⟩
  rw [show 469+(i-469)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4499 ≤ i) (hi : i < 4570) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6) (i-4499) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 4499+(i-4499)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt6 (i-4499) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg471 : ∀ k : Fin 1, 4639 ≤ seedRef (471+k.val) ∧ seedRef (471+k.val) < 4701 ∧ seedMask (471+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (471+k.val)-4639) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 471 ≤ i) (hi : i < 472) : 4639 ≤ seedRef (i) ∧ seedRef (i) < 4701 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-4639) := by
  have h := origin8Pg471 ⟨i-471,by omega⟩
  rw [show 471+(i-471)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4639 ≤ i) (hi : i < 4701) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-4639) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 4639+(i-4639)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt8 (i-4639) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg472 : ∀ k : Fin 1, 4701 ≤ seedRef (472+k.val) ∧ seedRef (472+k.val) < 4755 ∧ seedMask (472+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (472+k.val)-4701) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 472 ≤ i) (hi : i < 473) : 4701 ≤ seedRef (i) ∧ seedRef (i) < 4755 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-4701) := by
  have h := origin9Pg472 ⟨i-472,by omega⟩
  rw [show 472+(i-472)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 4701 ≤ i) (hi : i < 4755) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (i-4701) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 4701+(i-4701)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt9 (i-4701) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg473 : ∀ k : Fin 5, 4806 ≤ seedRef (473+k.val) ∧ seedRef (473+k.val) < 4868 ∧ seedMask (473+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (473+k.val)-4806) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 473 ≤ i) (hi : i < 478) : 4806 ≤ seedRef (i) ∧ seedRef (i) < 4868 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-4806) := by
  have h := origin11Pg473 ⟨i-473,by omega⟩
  rw [show 473+(i-473)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 4806 ≤ i) (hi : i < 4868) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (i-4806) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 4806+(i-4806)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt11 (i-4806) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg478 : ∀ k : Fin 2, 4868 ≤ seedRef (478+k.val) ∧ seedRef (478+k.val) < 4918 ∧ seedMask (478+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (478+k.val)-4868) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 478 ≤ i) (hi : i < 480) : 4868 ≤ seedRef (i) ∧ seedRef (i) < 4918 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-4868) := by
  have h := origin12Pg478 ⟨i-478,by omega⟩
  rw [show 478+(i-478)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 4868 ≤ i) (hi : i < 4918) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh12) (i-4868) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 4868+(i-4868)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt12 (i-4868) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg480 : ∀ k : Fin 4, 4918 ≤ seedRef (480+k.val) ∧ seedRef (480+k.val) < 4947 ∧ seedMask (480+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (480+k.val)-4918) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 480 ≤ i) (hi : i < 484) : 4918 ≤ seedRef (i) ∧ seedRef (i) < 4947 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-4918) := by
  have h := origin13Pg480 ⟨i-480,by omega⟩
  rw [show 480+(i-480)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 4918 ≤ i) (hi : i < 4947) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (i-4918) := by
  simpa only [show 4918+(i-4918)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt13 (i-4918) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4947, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs471 : i < 471
  · by_cases hs456 : i < 456
    · by_cases hs453 : i < 453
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
    · by_cases hs468 : i < 468
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs469 : i < 469
        · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin4Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin6Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs473 : i < 473
    · by_cases hs472 : i < 472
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
    · by_cases hs478 : i < 478
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs480 : i < 480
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
theorem osLen : os.length = 108 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (i+29)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 44, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<108) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<108) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25Split13
open U25Split13 Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  by_cases h : i<4947
  · exact hf i h
  · rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State13]
    have hb : ¬ i < 4918 := by omega
    simp only [if_neg hb]
    have hj : i-4947 < 108 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4947) hj
    rw [show i-4918 = (i-4947)+29 by omega]
    change Sat f (wantedMask (i-4947))
    rw [q]
    exact outGood f good _ hj
