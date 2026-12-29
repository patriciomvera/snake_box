import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x4600b00380100064028008, 0x2480a4032009, 0x112009, 0x42206a01d00b805800a, 0x14a02d013809600a, 0x3600b, 0x8240b803c010006802800c, 0xa603300b8050026812808800c, 0x36814409a00d, 0x40a07202d01580a8012, 0x8240fe07d03d81580a8012, 0x126013, 0xd4032015, 0x66e0130018, 0x104042019, 0x184042019, 0x1c80d4052019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x66e013c01e, 0x49e01e, 0x3f81840be01f, 0xa0030010004101f00f0070020, 0x155050018008002080f8070020, 0x1babd3709641f80f1076838019a0c0049820007c020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x184082021, 0x19ba04f0260082021, 0x142021, 0x3e41e20cb05a82a4122028, 0x1c80dc06a029, 0x2080e406a029, 0x548294112029, 0x54829c112029, 0x54829c14a029, 0x960152029, 0x3e81b409a02d, 0x15a02d, 0x1bc07e02f, 0x6d01780b805a8290126034, 0xda03d01700b50590290128034, 0x4ca034, 0x10407a035, 0x3e81d40aa035, 0x7a82d414a035, 0x7a82f416a035, 0x99016a035, 0x1a6e06002d8080036, 0x3f810407e03b, 0xbe03f010007d03a01b00b803c, 0xbe03f010007d03d01b00b803c, 0x15509c008203d, 0x17a03d, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0xd3703000d6040, 0xe004001820b50548280122040, 0xe004001820bc05c02c0140040, 0x34dc0c005d02b8158040, 0x1b22ca4830015a040, 0xd37679c180040, 0x69b0180040, 0x4e2040, 0x9c0182041, 0x18a045, 0xd4e69b4190048, 0x6a68190048, 0x30814409a049, 0x30814409e049, 0x1ca06d033019604a, 0x19604b, 0x6b1819804c, 0x30814409e04d, 0x1840ba04d, 0x3e81b40ca04d, 0x6b1819c04e, 0x3f81840be04f, 0x19e04f, 0x1a2051, 0x3f81840be057, 0x3f81840be05b, 0x1f40c205d, 0xbf03f810007f03d01d80dc05e, 0x1be05f, 0x1ac70728380126060, 0xd910380126060, 0x6c9358e0e006d03581a8060, 0xda76c841c8064, 0x6deb64206a, 0x364a06a, 0x69bb3ce06b, 0x369c06b, 0x1da06d, 0x1bd6dd56dec2020f207881f00f0072, 0xdd46dec1e4072, 0x6c88126073, 0x1b2307a82d40f8078, 0x1f2079, 0xdeb6ea41f807c, 0x6eac1f807c, 0xff04001fe0f6077037817c07e, 0xff04001fe0fa07b03b81bc07e, 0xdeb6ea41fc07e, 0x9641fe07f, 0x202081, 0x1128248114086, 0x6520114086, 0x548244112087, 0x6401a00cf05802a4122087, 0x67832418e087, 0x6401600a00488238118088, 0x6401a00b00500244118088, 0x3200d0058024411c088, 0xe483601a00b004c8258122088, 0x6401a00cd0580280122088, 0xd403a01700b00548298148088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7e03c41a20cb05e024c122089, 0x6482a4122089, 0x4580ea05d02b815808a, 0x4620ea05d02b815808a, 0x19608b, 0x6401a00b0050024411c08c, 0x6401a00cf058027c12208c, 0x8841b80bc050026812808c, 0x8c41b80bc050026812808c, 0x8c41d80bc05802b414808c, 0x68824411e08d, 0x2b412208d, 0x33412208d, 0x17a08d, 0x8c41dc0be05802bc14c08e, 0x67827c12208f, 0x6782bc12208f, 0x2bc14e08f, 0x2fc15e08f, 0x67832c18e08f, 0x6f833c19608f, 0x77833c19608f, 0x2000f1074039c1c20da06803341960bc0580268128091, 0x284132091, 0x3300f906482d4132091, 0x28413e091, 0xe506401b40d006582c013e091, 0x304142091, 0x384142091, 0x7882c4152091, 0x788344192091, 0x1ca0788344196091, 0x78834419a091, 0x78834419e091, 0x7883841a2091, 0x12a093, 0x12e093, 0x136093, 0x6d01e80bc05c02d4148093, 0x166093, 0x1aa093, 0x1ae093, 0x6b241d4093, 0xdd56d3c1d4093, 0x1e6093, 0x3290093, 0x6c8b58e093, 0x3640093, 0x7601c00d906b0350190098, 0x8a01f40be05e02ec16409a, 0x8b01f40be05e02ec16409a, 0x6f81800bf05d02d815c09e, 0x5f82dc15e09f, 0x7f82fc15e09f, 0x17a0a1, 0x5a82b41520a5, 0x7282d41520a5, 0x8941ec0ee074039c18c0a6, 0x8c01ec0ee074039c18c0a6, 0x7382bc1520a7, 0x7382dc1520a7, 0x2fc15e0a7, 0x3bc15e0a7, 0x39c18e0a7, 0x3bc1ce0a7, 0x3dc1ce0a7, 0x7c82e416a0a9, 0x7e02000f9072836016a0a9, 0x45810007c83c81de0ea074036016a0a9, 0x7c83c41d20a9, 0x684815c0ac, 0x3d80fc07683901980ac, 0x2f416a0ad, 0x1760ad, 0x7883b419a0ad, 0x6f81fc0c005f82e816c0ae, 0x3bc17e0af, 0x7f83c41de0af, 0x7e03e00fd07c83c41d00e706802e016a0b0, 0x8b03e00ff07c83c41d40e807203401700b0, 0xf803fc1f20f1074039c1a00b0, 0x7c01e20ee07603a01a00b0, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x2f41760b5, 0x30417a0b5, 0x3f417a0b5, 0x7c83d41ca0b5, 0x7e83e41ea0b5, 0x7c83dc1ce0b7, 0x7e01f20f607a03a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x3ec17e0bb, 0x4e20c0, 0x8083e41e20c1, 0x1c407203501980c5, 0x73833c1920c7, 0x3bc1ce0c7, 0x76837419a0cb, 0xe5036819c0cb, 0x1d60cb, 0x8701f80e006e83681a80cc, 0x8a01f80e006e83681a80cc, 0x7883b41ca0cd, 0x7781fc0e006f83681ac0ce, 0x7883bc1ce0cf, 0x8083c41da0d1, 0x1b22d6383681ac0d4, 0x8083e41ea0d9, 0x5541fa07f03f01f60da, 0x8083e41e20e1, 0x22507903a81cc0e4, 0xdbd6c841d40e4, 0x1ce0e5, 0x7f83c41de0e7, 0x3dc1de0e7, 0x7f83e41ee0e7, 0x6c8b2920eb, 0x8083f41f20f1, 0x8083fc1f20f1, 0x8083e41ee0f5, 0x41a119, 0x37ae119, 0x408141, 0x410141, 0x418141, 0x420141, 0x428141, 0x37ae141, 0x40a14b, 0x41214d, 0x42a161, 0x41217d, 0x40a17f, 0x440191, 0x448191, 0x452191, 0x45a191, 0x462191, 0x440199, 0x44a199, 0x450199, 0x44019f, 0x45019f, 0x46219f, 0x44a1a9, 0x4421b5, 0x44a1b5, 0x44a1b7, 0x43a1bf, 0x4401bf, 0x4501bf, 0x4581bf, 0x4621bf, 0x4401c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x44a1c9, 0x43a1cb, 0x4421cb, 0x4521cb, 0x45a1cb, 0x4601cb, 0x44a1d9, 0x4501df, 0x4581ed, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x44a1f9, 0x4581fb, 0x43a1ff, 0x4b224f, 0x9c44ca259, 0x4ce259, 0x556259, 0x55a259, 0x1560aa84e0264, 0x33cd9b9, 0x33d19bb, 0x34d99e7, 0x34dd9e9, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x37adbab, 0x22d0e506401a00cc06582c0152091, 0x8901f20f106582d4152091, 0x110837016a0a50500268118035, 0x37c0fe06002fc16c09e, 0x7e03e010007c83d01e20e807383401700b0, 0x12706781bc09f04d025812208e, 0x7c41a00cc06582c0152091, 0xdeb6c881f80f206601a80c205d, 0x364419807c832016a09104381840b4059, 0x3e41e20db06582d4152091, 0x13306d81ec0b805b82c814c096, 0x6601700b5054826412c091, 0x3e41e20cb05a82a4122087, 0x2aa11083f81f80ea06d02f81780b205702b013408a, 0xdbde84c55410107f03f01e20da06002d812607c03c00d4052020, 0x2820fc07503901c009304001f40d8035, 0xd4e03f81c00da064030013c09804982000fa040, 0x2aa08083f81f80f107503901c00da06002d815c0ac04f024c0f006c02080d4052020, 0x14108083f01ea0f107503901c00b504981e00d8035, 0x69b85541b60a003d81800ba05c02d81640ae04f025810004101a80b0052020, 0x4001e20e807283401960bd05a82b8152091, 0xf9078833c1960be05a82a414c091, 0x22c06582f416a0ae, 0x15508b03f00fb07c83c41d40da06802d41600a9, 0x1f20f1068032c17c0b505702a414c091, 0xda03e41ca0bc05a82c8152094, 0x13306d817c0b805b82c814c096, 0x1fc0f907883981960b605a82a414c091, 0x1fc0f9078832c1920be05a82a414c091, 0x1fc0f907b03c41960be05a82a414c091, 0xf803e41e20ee0740384160091, 0x1fc0f907883401960be05a82a414c091, 0x4381fa0d403f81f80e806e03681a20b805a82c01520a604d025012208f]
def ts : List Step := [⟨0x2020fe07c83c41960be05a82a414c091,47,0x2c003e009f01540548043815c01c203a407a00f201c004bc086810f013c02700508120023c0470095015a01de05640ab815601400274035814800fa044009e812e004a007c05d8127023e037c0a88145012c02f804c815b⟩, ⟨0xfe07c83c41960be05a82a414c091,45,0x7500f202c006080c001a40354066815d0132056c054815a01de05640ac00ed02ae02f804b010d024204a405080a2028e04200918127023e037c0a8814502ac028004e806b029001f4088013d025c009400f80bb⟩, ⟨0x44a10007f83e41e40ea074036016a0a9,6,0x7800eb01ac02f005d8129⟩, ⟨0x4580ff07c83c41960c905a82a414c091,12,0x162032003a809700f402f804b00bb01c0043409e8127⟩, ⟨0x7c83c41960be05a82a414c091,29,0xc602a8056804d80a902c0057c079815e024e047c06f8151017c02580700121028a029405080a2028e0274035814800fa042009e80bb⟩, ⟨0xf883401960b00548280122088,4,0xe804140a10127⟩, ⟨0x7c83c41c20cb05a82a414e091,23,0x5400aa80eb016e02e40ad0162013603a804a80be012c038008780a5013802800358148027a01f4011801f⟩, ⟨0x8941f20f207783401960b505902c01520a70500250122088,10,0x82807102a402180aa80eb016e02e4070010f⟩, ⟨0xd006582f416a0b00570280122088,4,0x20a01c40a90086⟩, ⟨0x11683401960b00548280122088,4,0xe804f008f8105⟩, ⟨0x1e20ed06d03401960b00568280122088,7,0x474081004700e2030c0420048⟩, ⟨0x8b044a22107903c41da0da06582d41520a70500268128091,11,0x54805a008001d603780718085008e04740700048⟩, ⟨0x3e00f907883401960b5054829c140091,28,0x2aa0300043007400e204080b401670246059807900ca0198059005f0096021e051404f00a5013802800358148027a01f4011801f⟩, ⟨0x65244581f80db05001fc0f907b03d41e20ea07003681a00c806002f81780b605a82c015c0a904f026012608a04000d4052020,18,0x31003d0298053c013807b0156054c03180bb025e009404f009d014004dc09c80a3⟩, ⟨0x1f007c83c41a00cb05f02d4152091,64,0x29805280a680bf018604f008f810502d4053803c005e01d001a806500cc017402e006480b9016a02d006900ec01d600a404f815501240250057801e02d2018c05f0096025e00940878110023604a40a2806c014a027005000a8028e027408400bb0272028c0358148027a01f407000240046007c0b18161⟩, ⟨0x2590ff03fc1f20f607883b81bc0be,3,0x19803480f3⟩, ⟨0x7c83c41a00cb05f02d4152091,45,0xc3010405240b600ba01a403ac0470089011a027c0aa807201be02bc0428105025604740b101420250049c092012502d6025805d80e0025e00940878145013c029404e00a000d6052009e807d0048008c0b0801f⟩, ⟨0x7c83c41960be05e02d4152091,48,0x104021003d80ab01d2039807980d6017402d006900eb013e055405f009601c004bc012810f0252051404f00a501380280012001f0152025c0a3809d021002ec051016302c20484050806b029004f403e81200254047c04c016d⟩, ⟨0x3e41e20cb05f02d4152091,15,0x2280380152010c02bc0b70106023e048004c016d0046058404b001f⟩, ⟨0x78832c17a0b505802b8122088,5,0x98023e05940a900af⟩, ⟨0x9383f01d807e03e41ec0f107403801b40d606a03441960bf05e02e016c09a04c0258128091,20,0x10602040a08092027e039007980da01c4048808a810c01ac047809000a90130025c04c809a⟩, ⟨0x7c83c41960b5054829c140091,39,0x5a40b10171017402d407581550140029407000d2013e043c0120170016c008c04b016302de051c08400a20142027004e809e00d6052003e81450252048409e812c004a007c05d80be⟩, ⟨0x7c03900fc07c83d41e20ee07383901c00da068032c18c0c005f82d815c0a904f026012609104400d4052020,28,0x29805280a680bf018604f0082811d00f00450089005e01d001a809f80ca0198032403180be012c04bc0128139014603b007000a8⟩, ⟨0x3e41e20cb05a82a414e091,62,0x33806901e603600468072027e02b006f81050256044408e8127024804940b98092012800780b90171017402e005c80b501a403ac014809f02aa05c00b180b60046009005f009601c004b0012801f021e046c0908129028a0278052809c014002840510147013a01ac0a4007d021004f405d816f⟩, ⟨0x8943e20f907883a01ce0da068032c17e0b00530284122088,16,0x27e034c07800b201ca023003900df020a044408e81270248049404a0092⟩, ⟨0x9643e01ca07e03c41d00e707203801b40d0065830016009304000f8052020,34,0x32014b01f8005c0108035007e04d8030013800c2039c09d001900bc0328072804701be012005280a1014404dc09c80a301d80380054002b02620364098012f⟩, ⟨0x2660db03e41ce0b805b82c814c096,2,0xa300d3⟩, ⟨0x37e0fc07883a01ce0e407003681a00cb06002a4126091044020007c029,10,0xbb001e024c059808e81130228044804b0025⟩, ⟨0x1ca07b03c41d00e706d03401960c9058029813e091,6,0x59810601b8039404980df⟩, ⟨0x3f01d80e407101fc0f907b03d01e20e707203681a00cb06002fc1700b605602a414c0980498244110029,26,0x6e80ca00ec030006d8074020c04800bc812302cc0588049013f02f002a407900ea00d4035006b80be012c02840510038⟩, ⟨0x3e41e20ee068032c16a0a90500244110035,28,0x20404f806f0074010a030009180ca018e05980b10129013c02c007580b100ea05d004b010d017602f8052806b029004f403e80e0⟩, ⟨0x1fc0f907883401960c005a82a4122088,48,0xd405e00a000c7027e05d404a809202f603bc0bd011a023604840948145028e042001c016f016005dc07580b1014a0380050009d00d6052003e8110025c00b8015813101b204c00978025003e01d40ba0096021a04f405d80be⟩, ⟨0xf907883401960c005a82a4122088,27,0x35c07800f302f800b8015813101b204bc0980025003e04a407580b100ea05d004b010d017602f8052806b029004f403e80e0⟩, ⟨0x7c83c41a00cb05a82a4122088,32,0x20c048003a00df0180039409180cb0198031c0b30162012803680be80eb016202c003a80be012c02ec070010d02520514052806b029004f403e8174⟩, ⟨0xf9078839c1a00cb06082d4152091,28,0x1ca033006f8126023a045c08b003a008204b401800290128036806780be012c02ec012810f028a01ac0a4013d00fa00880bf001f⟩, ⟨0x1f80ec04001f20f107783a01ce0da06b03501a00cb064030017e0b805b02d416009a04c0250122035,21,0xc00184032c062008f024e048c08a80a9005e034808f812001ac035c06f80ef01dc039406280ed⟩, ⟨0x10007c83c41ce0d006582d4152091,52,0x11e00bc05480d702be03c009f8093020a044408e8142024e049009280cc030002f804b00e0024204a40a2809e014a027005080a2028e04200b7807a02fc05dc0ba00a0013a01ac0a4007d022004f409700bb005604c406c817f026004bc012801f⟩, ⟨0x3e20fe06d03401960c005f82d8160091,8,0x12604fc0828111023a049c0920125⟩, ⟨0x1a6e07003681ac0d40600260080021,10,0x78058001a04e002d8132026c00e401f003f⟩, ⟨0x5042020fc07883a81c80e004981e00d8035,10,0x30813a00be04ec0a580fc014a03b0054006a⟩, ⟨0xd4e03801b40c806002d813009302000d4052008,23,0x3d809d8000027400440060058014e003409c005b004004c80218136030600e4018803e007e02840510137⟩, ⟨0x1f008083f81f80f107503a01ce0e006d03401900c0058024c0f004101f00e006a020,31,0x68027005300d00118022005f00c0013409c00e500ae018407380ca0274017807f813b030803ec07e0017014a028405100ec01da02a0035002c⟩, ⟨0x7c83c41ce0d006582d4152091,54,0x2c013800b604d802e013402640034007001c030c00840c2818201e403cc0750181005604c406c817f02ee018c05f0096025e04c00970025003e04400a280a0014202880a3809d021002ec09b8139014601ac0a4013d00fa038001c016f02e8000803d017e⟩, ⟨0xf907883401960b50548244082021,38,0xab80ad015c05400750056027004d809a0132001a0074007001c017c051c04e8108017604cc09a81370272028c0b7817402aa03ac0c380a501c0028004e006b029001f4087813d⟩, ⟨0x4001e20e807283401960bf05e82d4152091,10,0x83012800fc033004580c502a002580578086⟩, ⟨0x7c83c41a00cb05a82a4122041,53,0x22003000681320268011009b013800ae039c09d00f5027603e407e0017031000840a280a10144051c04e81080070000803d002a01a202ec011017e003e00d8067806a01d406240aa80a00138043c0758187014a01ac0a4013d00fa03800b780be⟩, ⟨0x3e41e20d006582d4152091,44,0x2740194053814c027002b409b003c007e06280ab80f301d401a80c480cf019c0340060815501d6061c03d017e017c043c0a280a5013802800a3809d021002ec09b8139014601ac0a4013d00fa03800b78174⟩, ⟨0x1ac7d3704601c00da06b0350180098024810006a029,12,0x4008800c00200160006805b0264060c01c803e⟩, ⟨0x1c007c83c41820b805a82c0122040,4,0x76025006d00cf⟩, ⟨0x1a9c1560aa83800f907883801b40c805c02d41600980498244080029,16,0x27603d809d018c014e04e009b0043007e06340158131008002840510137⟩, ⟨0x7c83d41e20cb05a82a4122035,15,0x1d403c802e005e034805f0096017604340358148027a01f40ba018b⟩, ⟨0xa003e41e20cb06002d4152091,63,0x5700a0801d01c4039000c00f201e601a806a818f004200ac09880d9017c04b00868129013c02700998135026e00e00b781740134026405480a20242028408e010c0254047c091011e031c04600900098012e026c0c58139014603800a3809d021001ac0a4013d00fa0514098012f004a007c05d8096⟩, ⟨0x3e41e20cb06082d4152091,39,0x2c00600029019a063c06900bd01aa055406d00cf017c0258070010f0252029404e00a0013202a404d8147013a042005d80a2012e0484050806b029004f403e8123024e047c04c018b⟩, ⟨0x1f20f106582d4152091,63,0x1a00270060003401680a1801c009a03c8079806a00ba015c03080e701aa029009d018f01fe04ec01580fb01f804c40c800d90322063808c01200152026004b809901360268028018b0272051c05180a801440284052809d00d605200a281290242042009e8130025e009400f807d01c002f804b00bb⟩, ⟨0x6b182c00f1070034412208003f81840b8020,5,0x4e009a006804d0050⟩, ⟨0xb0038010007f030813c09a020,4,0x340138025004b⟩, ⟨0x14107f03f010007f03e81d80d406102f01640a204d02080d4032012,22,0x28003000c00c80040026005000dc01a005400140048009800c01f4040407b810001f0012c016001c⟩, ⟨0x1a9a0a083f81f80f907403801b00d4068033016a0b205802a412c09404882000fe07d03b01a80c205e026810406a012,27,0x218038815501b6041008c810e00ee0424083807301220240006819500f40110022801b003403fc07d804b026404d009b001c⟩, ⟨0x14108083e41e40f106c033016a0a904982440ec035,67,0x21803f815500b20410087004c021604280198141005a02200048014002a0148028801600aa06580268194032601a002f8060003800b0099005a007e04d002e81360148012c024813801e2015c03080a7014c02a005080a00138002c04e809e00c602f804b006a01b403a807980f201ee040007c00ff01f604e809d80fc⟩, ⟨0x358c0e806c02c015209104381840a204d,12,0x23601e0081806f00dc011002680450094014009c006d⟩, ⟨0x5041f20e806c034019e0cc05a82c015209104381840b4059028013401800a,19,0x1dc0a20042023604200038103000801b802780fd01ee03f807c013a027603f0036804b⟩]
def os : List (Nat × Nat) := [(349,0x2020fe07c83c41960be05a82a414c091), (350,0xfe07c83c41960be05a82a414c091), (351,0x44a10007f83e41e40ea074036016a0a9), (352,0x4580ff07c83c41960c905a82a414c091), (353,0x7c83c41960be05a82a414c091), (354,0xf883401960b00548280122088), (355,0x7c83c41c20cb05a82a414e091), (356,0x8941f20f207783401960b505902c01520a70500250122088), (357,0xd006582f416a0b00570280122088), (358,0x11683401960b00548280122088), (359,0x1e20ed06d03401960b00568280122088), (360,0x8b044a22107903c41da0da06582d41520a70500268128091), (361,0x3e00f907883401960b5054829c140091), (362,0x65244581f80db05001fc0f907b03d41e20ea07003681a00c806002f81780b605a82c015c0a904f026012608a04000d4052020), (363,0x1f007c83c41a00cb05f02d4152091), (364,0x2590ff03fc1f20f607883b81bc0be), (365,0x7c83c41a00cb05f02d4152091), (366,0x7c83c41960be05e02d4152091), (367,0x3e41e20cb05f02d4152091), (368,0x78832c17a0b505802b8122088), (369,0x9383f01d807e03e41ec0f107403801b40d606a03441960bf05e02e016c09a04c0258128091), (370,0x7c83c41960b5054829c140091), (371,0x7c03900fc07c83d41e20ee07383901c00da068032c18c0c005f82d815c0a904f026012609104400d4052020), (372,0x3e41e20cb05a82a414e091), (373,0x8943e20f907883a01ce0da068032c17e0b00530284122088), (374,0x9643e01ca07e03c41d00e707203801b40d0065830016009304000f8052020), (375,0x2660db03e41ce0b805b82c814c096), (376,0x37e0fc07883a01ce0e407003681a00cb06002a4126091044020007c029), (377,0x1ca07b03c41d00e706d03401960c9058029813e091), (378,0x3f01d80e407101fc0f907b03d01e20e707203681a00cb06002fc1700b605602a414c0980498244110029), (379,0x3e41e20ee068032c16a0a90500244110035), (380,0x1fc0f907883401960c005a82a4122088), (381,0xf907883401960c005a82a4122088), (382,0x7c83c41a00cb05a82a4122088), (383,0xf9078839c1a00cb06082d4152091), (384,0x1f80ec04001f20f107783a01ce0da06b03501a00cb064030017e0b805b02d416009a04c0250122035), (385,0x10007c83c41ce0d006582d4152091), (386,0x3e20fe06d03401960c005f82d8160091), (387,0x1a6e07003681ac0d40600260080021), (388,0x5042020fc07883a81c80e004981e00d8035), (389,0xd4e03801b40c806002d813009302000d4052008), (390,0x1f008083f81f80f107503a01ce0e006d03401900c0058024c0f004101f00e006a020), (391,0x7c83c41ce0d006582d4152091), (392,0xf907883401960b50548244082021), (393,0x4001e20e807283401960bf05e82d4152091), (394,0x7c83c41a00cb05a82a4122041), (395,0x3e41e20d006582d4152091), (396,0x1ac7d3704601c00da06b0350180098024810006a029), (397,0x1c007c83c41820b805a82c0122040), (398,0x1a9c1560aa83800f907883801b40c805c02d41600980498244080029), (399,0x7c83d41e20cb05a82a4122035), (400,0xa003e41e20cb06002d4152091), (401,0x3e41e20cb06082d4152091), (402,0x1f20f106582d4152091), (403,0x6b182c00f1070034412208003f81840b8020), (404,0xb0038010007f030813c09a020), (405,0x14107f03f010007f03e81d80d406102f01640a204d02080d4032012), (406,0x1a9a0a083f81f80f907403801b00d4068033016a0b205802a412c09404882000fe07d03b01a80c205e026810406a012), (407,0x14108083e41e40f106c033016a0a904982440ec035), (408,0x358c0e806c02c015209104381840a204d), (409,0x5041f20e806c034019e0cc05a82c015209104381840b4059028013401800a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 349 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3861c20e0870237d9bd4ddc6e63691b10d746af3561a30c3261730b1840c025f72f09734b965642a4150ca2250728114049be4de26410f486042d20f106c8023f41f90f3473e39e1a68d2c69233919b0cd465c2bc14d0a3c5122010f087183701b40d7066c2f8141 else (if page<2 then 0x5adad656a6b475a32c65628b0a584ac1d606aee576aba95caae256daad151ca74538299d4bea4c525a915446a224f5a7893909c24dfa68932c9934c4261d294915481a4051ba8d045ea2a50fc84f418a0ad0447fe3fd1facfd07b33d29e18f087813bf9d70e7470e else 0x6a4b521a6ad34698b46da34d186893445a1ad09683340d9e2cec66ab2e9970ca9647b2398c6c13608303d81cc0c605b025810c076033015806c025f8afc17dcbeb5f52f797b2bd85eaaf517a0bcd5e5aec5760bac5d4ae9d738b9a5c72dfd6ecb745b62da16c2b5d)) else (if page<4 then 0x7f93f3df8efb37d8bec1f5efae7d6bdb1ed0f4079b3cd5e44f147893c45e08f0377f3bd1daced4756baadd36e8f74639f9cf6e7a73a39cdca4e43719b869c2ade86ea3741b9edce6e4b6e5b6edb06d7b6b9b0cd846c1b609b02d7c6bcb5e1ae2d656af3565ab0d51 else (if page<5 then 0x8c245f62f917b8b5c5922b11578ab455229b14b8a4c51e25b12a894c49e24d11e887441a1fd0ef87743b61d70ea871433e1910b385942c615f0ae855427a13b09b84cc25e12b094849c24612108684041fe0dd05f82ec16e0af05682ac13609904b825412605f029 else 0x1242920c90247f23e91dc8ea46322d91548a6451226910487a439212908483a41b20b8f0474e3971c48dfc692331190))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 60, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4460 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 316) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4460 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4460) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg316 : ∀ k : Fin 7, 4460 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 4528 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (316+k.val)-4460) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 323) : 4460 ≤ seedRef (i) ∧ seedRef (i) < 4528 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4460) := by
  have h := origin1Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4460 ≤ i) (hi : i < 4528) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4460) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4460+(i-4460)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4460) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg323 : ∀ k : Fin 5, 4528 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 4603 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (323+k.val)-4528) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 328) : 4528 ≤ seedRef (i) ∧ seedRef (i) < 4603 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4528) := by
  have h := origin2Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4528 ≤ i) (hi : i < 4603) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4528) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4528+(i-4528)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4528) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg328 : ∀ k : Fin 21, 4603 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 4675 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (328+k.val)-4603) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 349) : 4603 ≤ seedRef (i) ∧ seedRef (i) < 4675 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4603) := by
  have h := origin3Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4603 ≤ i) (hi : i < 4675) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4603) := by
  simpa only [show 4603+(i-4603)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4603) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4675, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs323 : i < 323
  · by_cases hs316 : i < 316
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
  · by_cases hs328 : i < 328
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
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<61) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<61) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4]
  by_cases h : i<4675
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4675 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4675) hj
    change Sat f (wantedMask (i-4675))
    rw [q]
    exact outGood f good _ hj
