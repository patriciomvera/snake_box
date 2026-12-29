import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x66e800c004, 0xdeb813c09a030010007c010005, 0xf806402e007, 0x6f5f37409803281600ae05501c80d405a0220100064014008, 0xdeb813c09a030010007c018008, 0x1bd7d20684f3741b607b02c8152096043017809e04d020806401c008, 0x6f5f31c2a0124033819806002e013c09a03c0100074032008, 0xdb3ebd049010007c83841b00cf06482e01520a2050026010c06001d00e0040008, 0x33d0118051026010c05802a80e0044008, 0x66e8032009, 0x9640d2009, 0xcdd026010c009, 0xdebebd3481a13cdd0a844ba10007883a01a80c105c02a414009804402180b005701c808803200a, 0x12600b, 0x67a014400b, 0x6f5f374055028013c088030012008003200c, 0x13405a00d, 0xd0a679c3580ec055029009a00d, 0x11a00d, 0x8300bc03e010007c02c00e, 0xa703380dc05e028013c08c00e, 0x6e4c19c06b028013c08c00e, 0x13c03e00f, 0x1ac8d4d85301ca0c906281b009400f, 0x11e00f, 0x4d80ec03e01c00dc064016, 0x5580ec05e02b814808c016, 0x2b80dc032017, 0x2c815c032017, 0xd4e0a842000e806c03041700a90510218074018, 0x4c0218076018, 0x1a9c051026010c018, 0xcdd026010c018, 0xe083a01b00d006482e01600a2050026410c018, 0x492018, 0x19ba12e046013006002c0154040019, 0xcdd0218042019, 0x6f5f37409804301700b005701c80d405a019, 0x1bd7cdd026010c05802800e0060019, 0x3c80e406e019, 0x608104072019, 0x36cdb0bcf404602000d006082a414009804402180f206002c0100074019, 0x36cfaf408003f41ba0d806082e01520a20430100074019, 0x19ba12e04601300860300160080019, 0x1af4d4d85201fe0e106f81a0092019, 0x3c81640aa019, 0x3c81640ae019, 0x35e9ac706b03500b2019, 0x920132019, 0xcdd021803c01c, 0x28008002080f806a01d, 0x4c0218082021, 0x37afb66d7a6a6f3d010007503a01c20df06a03241520a2050026012608603f819c0c004d02300d4052022, 0x452023, 0x45a023, 0x36cc023, 0xdc983f81f80f003881b00d00650280110060024, 0x5481a4052025, 0x3280d405a025, 0x8340ec06e034019c08c026, 0x14e027, 0x11884001d00c105c02b41520a0044010005a028, 0x36ce2a008003c81b00cf06082e01520a20430100074028, 0x2000e806082d415a0a90500220080028, 0x15004001fa0e807283041700a90500220080028, 0x4ba22c08003a01820b80548280110028, 0x54022c08003a01820b80548280110028, 0x1b6715004001820b8054828c110028, 0x2480d403a01ca0b805802a4110028, 0x1b0b08003a01820b805682a4146028, 0x4b2028, 0xdebe6e813008602c00d4060029, 0x3881a40ca029, 0x3881a40ce029, 0x1b0b05181c40d2029, 0x1af507801c40d2029, 0x1b0b07c01c40d2029, 0x36160fe07e01c40d2029, 0x1bd6d8581c40d2029, 0x960152029, 0x11083b01780b005702b414802c, 0x1a14cf38a803580ec07282f015402c, 0xd0a679c15802c, 0x4ba02c, 0xb803c00e2068033813c09a02d, 0x3881b409a02d, 0xdebe6e813008602c0140070030, 0x2040e2031, 0xa800e2031, 0x76033, 0x1b66d8584001a00c105682a41400880430100074034, 0x36cdb0b05a0218074034, 0x1a40d0986d01e80bc05c02c8148034, 0x66e82300980430160070035, 0x3c81dc0ae037, 0x608204082039, 0x9640d2039, 0x36cfaf415084001d00d806783041700a9051021808003a, 0x1b6708003e41820b8054821808003a, 0xdb3ec2c2000f806803041520a2050026011008603881800b003a, 0x1a4107e81980c803a, 0xfe07e03c81d407e03e01c80d403a, 0x1820b805482180e003a, 0x36179bb04301f80f803a, 0xa843c210007403601820b8054828810c03a, 0x1900c105c02a410c03a, 0x1c00c105c02a410c03a, 0x1b66d85e9041d403a, 0x6a7348203a, 0x7e03b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0x38414203b, 0x1b93080838418203b, 0xdb283841a203b, 0x367203b, 0x17a03d, 0x17e03f, 0x10007e83841b00d506803041700a204402180c0040, 0x8003fc1f20e807083601a00c105482800c0040, 0x2480e004001fa0c105c02800c0040, 0x26412e09200c0040, 0x10007283841b00d006082e01520a204c822010c040, 0x10007f03e41e20d806803041700a9051026410c040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x1c907e83e41d00d806082e0140040, 0x1b6704081c80e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x1b9307582040e2041, 0x1b9307c02040e2041, 0x1bd6dc982040e2041, 0x924182041, 0x960182041, 0x974182041, 0x18a045, 0x18e047, 0x5600f006002c81580a8048, 0x192049, 0xd604b, 0xd646a6c3980ec06e032818804c, 0xd646a6c19804c, 0xdeb87201d00e106c034019c0cc06482a40dc06c02f017009e04d, 0x361617007c03c010007803881a009e04d, 0x35e9a9b070837c0ac04e, 0x7381dc0de067832818c04e, 0xd646a6c19c04e, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x3881bc0ce04f, 0x361617007f03f01e00e604001c40d004f, 0x3f81c40de04f, 0xf003881ac0d0050, 0x5c01e008003881b80d0050, 0x1b0b07802000d6050, 0x4081c40d2051, 0x1a9b06703300e2051, 0xe6053, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x1aa055, 0xd7a6b1c1ac056, 0x1ae057, 0x510218100058, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1be05f, 0x361610106082180f0060, 0x6d9c4b00e106c03401820b8054828c110060, 0x7803bc10007f03841b80d0067028013c060, 0x36ce1e008003c81c20d806a834013e060, 0x10007403841ae0cf06482a4140060, 0x1fe0f907403841b00d005f82e0140060, 0x4001fa0f907403841b00d506802e0140060, 0x4001fe0f907403841b00d706802e0140060, 0x4001f20f407403841b80d806802e0140060, 0x4001f20f607403841b80d806802e0140060, 0xe484001f20f207503a01c20d806802e0140060, 0x4500fd07c83a01c20d806802e0140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x19e8cdd83e41e40e806482e0144060, 0x1b0b08083c4182060, 0xd9c6c2c1c0060, 0xc105c02a410c061, 0x1b66d8581a80cc064, 0x1b0b07303900cc064, 0x1b0b07c03900f0064, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0x3f81e40ee067, 0x1ce067, 0x7881c40da069, 0x7881c40de069, 0x4081e40e2069, 0x36160fe07e01e40e2069, 0xd7a81e40e2069, 0x7882040e2069, 0xa84102069, 0x1d2069, 0xda06b, 0xdc983f81f806b, 0x37260fe07e03e0102071, 0x1bd6dc983e0102071, 0xa801e2071, 0xee073, 0x35ea073, 0x6d9b616073, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x1b9307f03f01f0078, 0x1bd6db283f81f0078, 0x6d9c1f0078, 0x1f2079, 0xd85828c0fc07c, 0x6bd40fc07c, 0x1fa07d, 0xdeb6e4c1fc07e, 0x1fe07f, 0x202081, 0x11683401600a20500248110086, 0x23106c03401820b80510264110086, 0x2310510248114086, 0x32c0d604f026012e086, 0x45a0d806802e01600a90510280132086, 0xdb389201f20e106c03401820b80548288132086, 0x10e828813e086, 0x6798144086, 0xd4d02e0152086, 0xd8502e0152086, 0x38c0e606b033818e086, 0x3ac1a8086, 0x3e41e6086, 0x1b66d85e7a3376086, 0x3724086, 0x4620d00580280116088, 0x8a41a00b00500238118088, 0xd403a01700b00548298148088, 0x2000f9074039c1b00d006482e014e088, 0x8003e41ca0d50680324170088, 0x1f80e404001f20e50708324170088, 0x11104001f20e50708324170088, 0x7201d00e506c0334192088, 0x324152089, 0x34299e712e06b01fa0e506082b415208c, 0x23106602f414a08d, 0x12e093, 0x166093, 0x3a80dc06c0354188093, 0x1a6093, 0x7581ec0de06c035c1a4096, 0x492098, 0x7201d00d50668324152099, 0x708364192099, 0x7002000c105f02f01700a0, 0x92438010006082f01700a0, 0x3841820a1, 0x4601f808003fc1f20df06c02e01520a2, 0x7842000ff07c83c81d40e807203601700a2, 0x4520f207503981c80a2, 0x6d9b6160a3, 0x39418a0a5, 0x5f82bc1560a7, 0x7001f20e106082f81780a9, 0x7201d00d806803241880a9, 0x7201d00e106c032418c0a9, 0xe403e41d00d506803341920a9, 0x36cdb0b12e07201d40e106b83341920a9, 0x7201d00e106b833c1920a9, 0x7483941920a9, 0x36cdb0b07503a41920a9, 0x7883a41920a9, 0x6a81580ab, 0x4ba0ac, 0x1af507083641920ad, 0x23008003f81f80f207883a01a00b0, 0x1820b1, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3f41ba0bd, 0x9941ea0bd, 0x3fc1be0bf, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x1bd6d8584041c20c1, 0x6a83341920c5, 0x1c407203501980c5, 0x7a83741aa0c5, 0x3b41ca0c5, 0x3d41ca0c5, 0x6b833c1920c7, 0x73835c1920c7, 0x3dc1ce0c7, 0x3841a20c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x7c83841b20c9, 0x1d60cb, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7e83841ba0d5, 0x3f41ea0dd, 0x1b66d8583a81cc0e4, 0x1d60e5, 0x11803f81f80e5, 0x1d60e7, 0x7f83e41ee0e7, 0x11083f81f80e7, 0x11803f81f80e7, 0x22107f03f01e40ea, 0x22307f03f01e40ea, 0x22c07f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x1fa0eb, 0x1fe0eb, 0x6f5b6160eb, 0x36ce0eb, 0x5420f0, 0xdb383f81f80f2, 0x1fe0f3, 0x6d9b6160f3, 0xdeb6e4c1fc0fc, 0x37ae119, 0x37ae137, 0x432141, 0x37ae149, 0x37ae14d, 0x40a14f, 0x37ae157, 0x41a159, 0x408171, 0x418171, 0x430171, 0x37ae171, 0x43a197, 0x4521a9, 0x4581a9, 0x4521ab, 0x4461ad, 0x4521ad, 0x4421b5, 0x43a1b7, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x45a1c5, 0x4601c5, 0x4521c7, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4501d5, 0x43a1df, 0x4461e1, 0x45a1e1, 0x4601e1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x337598f, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x37adb67, 0x10007f83a01be0d806703041700a90430100074028, 0x6d9c1820b805482180d003a, 0x36cc10007f836019e0c105c02a410c03a, 0x6d982000f906c033c1820b8054826410c03a, 0x6d985402480f084001fc0fc07c83601820b8054821809a04402000e8032008, 0x6e4f6cdb0b0b803c01c808003881a80d004d, 0x6f5f6cc2a008003f41d00e506c03041700a9043016008003a, 0xdb304001fc0f106c03581820b805482180b203a, 0x10006c033c1820b805482180d003a, 0x36cc10007803a41c20d806482e01520a004301c40d0060, 0x4001fe0d806082e01520a204c821810203a, 0x6d982000ff07c83a01b00c105c02a410c08102c813c074030, 0x66e818209804302040e20580280104060019, 0xdb36c2c3900f807803a81cc0e106482a410c08003881a009e019, 0x36cc1c807c03c01d40e807083601920b8054821810007e03881a009e019, 0x2000ff07803601820b805482180d003a, 0x8003e41d00d806703041700a9051026410c03a, 0x6d9b61624808003f81f20ea07303841920c105c02200c0040]
def ts : List Step := [⟨0x1b6615007202000fe07c83a01cc0d806703041700a9043016408003a,63,0x8000001300020058018814f000c022c03b0075014801f803e80e902be05880ba81730232049005400a9016c02dc0c4808f021a02880750141027e065805d8103011803d80bd009401ce016003300d801fc002c012001f032a041c076017c02fa01b00bf8180030203a00860089021604a80350069⟩, ⟨0x1af4d6384001fc0f907903a01ce0e106c032418e0b805001800b2019,10,0x9d013102e400bc08d00b3025004a409b012a⟩, ⟨0x1c808003e41e00d806082e015208604081a00b203a,65,0x10900a20140085005201e0046c02a0155016405c8047815802b802d4092812601e6042007a80f400ca03000998153010402040418085032e0660085810c01da06080bf011701ec04a80a300d201cc05f403601430134025404a00e70328007c0ca818e00d2040c03500660176063408380e802fe06000c08186⟩, ⟨0x1b0bd646a6f3742a012407242000fe07c83c81d00e106c034019c0c105c028810c0810388180032008,33,0x100008014c018807a000c023c08e0075015004bc08c807d0158020c075014102e605b80af80e502da02d00b3016502d0058c076810302f4025002c0024⟩, ⟨0x1b66d8589202000fe07c83a81d00e106c032418e0c105c02200c0040,10,0x3c815f027405d40b9011a025206580818146⟩, ⟨0x4001f20f006c03041700a904302040d003a,56,0x7400e005e805a00aa015008a0053011e00ac0868153029003a80a0813f026c04d00cd819101120664085810c033403b407b012a028c025404a00e700b0050c0ca00fe003e002c0ca818e00d2040c03500660176063408380ec02f805f4036017f030006040740186⟩, ⟨0xe404001f20f007503601820b805482180d003a,71,0xc4019001600b801d800a00fa021402a40a6814a01be056808d80b702a00548059017402e404ec0b7015c012e025809300f3021003d006001330304045c07b017b01cc03b00be017d00d8026804a8094021604a804501970330043000f819502fe06000a3018102fc039c052819c020e03a00ca018e00d2040c03500660176050c0c68186⟩, ⟨0x7202000f907803601820b805482180d003a,29,0x1530130050409f819d033004300bf01460128039c0ca001f032a0638034810300d4019805d818d02fe06000c080a50338041c0c300e8⟩, ⟨0x2000f907803601820b805482180d003a,25,0x1530130050409b00b5016805980cf019c025405180740094031a06000c080e7031c0618034810300d4019805d8194⟩, ⟨0xe404001e00e606c03041700a904302040d003a,60,0x6802dc02d00df02de0148069815e00a800b403c808f003e03f8020018b01ea01ec06001330304045c01b80e602f805f4036017f0286026804a8094031a06000c080e7011404300c7010302a6033806d813f014001dc0668194020e03a00420066033e03b409500f600d201a805d8186⟩, ⟨0x6a702000fd07403601a00c906082e01440a00430180080018,5,0x790042007c0110117⟩, ⟨0x4001fa0d806082e01520a204c8218074019,15,0x46c05b010202e0057801800e001c6045c05d810301ec04a8034806a⟩, ⟨0x7202000f006c03041700a904302040d003a,54,0x2d00030228014c0130023034400bc00480240342028c05e012801840680050007702900334067008401da05f807b012a006e03b0007017c02fa01b00bf810701d0026804a8094031a06000c080e700b0050c0ca019f021806380c3010300d4019805d8069⟩, ⟨0x3727b0b11803f81f80f004001c40d004f,4,0x130054c09c8147⟩, ⟨0x7202000f006c03041700a904c82180d003a,50,0x6080dc01ac00ec0a981510078025c04b00f0017e042009181300262069005b017002c2055807000e301da06080c1811701ec041c074009a012a02500c681800302039c0ca019f021604a8045010c031c0618081806a00cc02ec03481a3⟩, ⟨0xdc9ec2f5e9ac707f03f01f00f0064831c100071034016409e019,7,0x4a00518098005c054c06a8147⟩, ⟨0x39010007803601820b805482180d003a,37,0xd6005c054c051809b025002640c90193027e069800f81a5014a068c08600ed030605f808380e802fe025404a018d03000604073818e030c01a4081806a00cc02ec0ca019f⟩, ⟨0xdc9892038010007f03e01820b805002040e2060,3,0x1e40668084⟩, ⟨0x3727b0b11083f81f80f004001c40d004f,4,0x130054c09c0147⟩, ⟨0x10007803601820b805482180d003a,44,0x2a6024406b002d011e02800980131035202940d4001f01fc02b00b700e002be03940b6816502d0058c0b201a7033e065007681830176019808180f6025401a4035010701d005fc04a018d030006040c300e7⟩, ⟨0x6d982000fe07c83c41b00c105c02a410c03a,28,0x264046408b0175007a0450029817701fc01f008b80f6028c013c0438179016c01a006780660224041c074012a00d2040c03500bb⟩, ⟨0xa8446210007403601820b8054828810c03a,14,0x1e811400a605dc07f00e0020603d8095006900d4013c0438179⟩, ⟨0x8003601820b805482180d003a,42,0xaa815d008801f407f0123023604c009881a2021604580b401610358061405b00b7010e013c00e806802f2044806781aa031a045c05d8066020603d8095006900d4041c0a300e802fe06000c08186⟩, ⟨0xdb305c01e00e907083601920b805802a414008604001c40d4068,24,0x1f605b007080ee02d205a80470122025e023c0c500ea025c04f4088011101da039c07b012a020e03a00c00181⟩, ⟨0x6c03041700a904c82180d003a,34,0x47818a01fe03a809a81680278038007180e701ec04a80838146030006040d701530242033008f812001da02e405d80e801bc06b40c30069020601a80330117⟩, ⟨0xdc9ec2f5e9a9b0e403f81f80f807803a01c20d806b832415208003881a00b2019,6,0x4a01a6021e04300bf0180⟩, ⟨0x3601820b805482180d003a,44,0x126049c097013e012402500b5813a0352058c0b201b0014600b800f81af035c054c06600a50242047c090011e017202a806f01ad01da05f8073811701760198081806a00d2041c0a300e802fe06000c08186⟩, ⟨0x1820b805482180d003a,58,0x601430080035005f00a700060094023805a0228014c0148008005605200888024019c021002b80de014003a8051800b003e0294096812b0258040005301b1001c03b00be017d00d805ec0bf80e60300041c0c08037030c03b4074017e01ce02ec033010301ec04a8034806a⟩, ⟨0x6d9f6162a008003041700a905182200e2069,2,0x21804a⟩, ⟨0xdb384001fe0d806082e01520a20430204074030,43,0x2dc0548105003403c800e002f0040028c045005600ce034404f80d00218017c0408080016802c403100d7013a063c06280e802fc039c05d8066020603d8095006900d403280d900dd028a05000a70184⟩, ⟨0xa802000ff06c03041700a9051026410c03a,19,0x41005b804c02e001080ba00e001c603a008b80bb00cc040c07b012a00d201a806501b2⟩, ⟨0x6d9c2000ff07c83c01b00c105c02a410c03a,75,0x3bc00c00f8000a040407d00e201e0057c06f815b02a805540ba817402e205cc0548137023003c405680b7017a041404780b801e404340be002f02fa007c036017f01280600003804b009201200050060008c00cc04380b4016202bc031017e01ce045c05d8103025401a80650145028006100bd80e6014a06d002c00fe036a06cc0d900f600d201980740143⟩, ⟨0x36ce10007f83c01b00c105c02a410c03a,22,0x5b8185007c05bc0438042008c01300db01b301d002ec033010301ec04a8034806a019406c80a18145⟩, ⟨0x2000ff07c83c01b00c105c02a410c03a,38,0x4e0190017801580248048009c0118014008700f002ec081812a00d201a806501b200b0025404a018701ce019800f817f030006040da8107028603b00be017d00d6050007401b7⟩, ⟨0x10007f83c01b00c105c02a410c03a,21,0xb7030a05bc0438042008c01300dc0187036e03a005d8066020603d8095006900d403280d90143⟩, ⟨0x36ce10007c83c01b00c105c02a410c03a,67,0x44c008808f01ee042009280f5020c00480cc000f001002e004a801f02f802500bf817d000e02840c000640066012c0248048007200d40ac8157011203900050060008c02d4058010b021802180440087028802d003100eb02fc039c05d8103025401a80650058037205080a4018401cc06cc0a181b201ec01a403300e8⟩, ⟨0x1b6708003c01b00c105c02a410c03a,27,0xa805b01a102fe05bc04381800084011806300c70098035c0dd01b301d002ec033010301ec04a8034806a019406c80a181b9⟩, ⟨0x36cc10007c83601820b8054826410c03a,6,0xc40195019406c808380e8⟩, ⟨0x1b6615004001fc0f906c03041700a90430100074028,27,0x49008c80ea02ea066c01e80b60216043008a005302de059c0bc0042008c03a005d810301ec04a8034806a019406c807f01bc⟩, ⟨0xdb30a802000fe07c83601820b8054821808003a,17,0x10c033601fc09f804d037a03a005d8066020601a807b0069019406c807f01bc⟩, ⟨0x6d9854010007f03e41b00c105c02a410c03a,56,0x2a027804a0017021c02b8099802f03300228004010b0218023406580a0016802f0058013f02980520024804d0090013802300280110021c0df000b003e06f0076817e01ce02ec0330103025401a403500ca036400dc083814601d805f00be806c02fe06000c080e8⟩, ⟨0x6e4f6160fe07e03e00e2069,2,0x6a80c6⟩, ⟨0x8003c01b00c105c02a410c03a,30,0x918130008001dc0e000b6021605800b78167010e0108023004c037e041c0dd81b901da03a005d8066020603d8095006900d403280d90143⟩, ⟨0xd8584041c20c104301c40d2060,4,0x18c047c09000aa⟩, ⟨0xdb383fc1b00c105c02a410c03a,24,0x30a018405b80c700d0035c05580f6009e01e0081808702f2033c0e081c200cc03a005d812a00d201a806501b2⟩, ⟨0x3fc1b00c105c02a410c03a,21,0xb7030a01a00c381070386040c09500690194013c0438179019e07040e101b200d402ec0740066⟩, ⟨0x6d9c1b00c105c02a410c03a,39,0x24004a008f015002a40308180026005a005b00b7018e07000d6006801ae0188055818401da039c08180f6025401a406500c40186021c0bc80cf038207080d9006a017603a003301c4⟩, ⟨0x1b00c105c02a410c03a,49,0xd6012000b4049008f014002a005480ae01480074098007702d002d805b818c02fe07000d60068014a06000d58107030207140e2008702f2030c06200c8019e0704076818301ce040c07b012a00d203280e101b200d4019805d80e8⟩, ⟨0xc105c02a410c03a,61,0xd40080029c05f002500060174004802401d805f00be8148003e01ac06480ce018a05fc006805b00c6029405080a30300037c01b003f008a0454020811400a605d80438046009803a807f012d025604b008000a6038c070806501b2025403d8034810300d4019807680e802fc039c08b80bb⟩, ⟨0x1fe0df06c03041700a904301a0092040,24,0x2bc038c03f001e023a00b0073811701b20368037006f029601c0038807201da01cc05d00740176071c0c180e8⟩, ⟨0xd6388c43ac0f606f03601a00c105c028814008804301e4076037,20,0x32006c02f0027014603f407e00f9003c038407700e0022e01b402c80da00dc01bc0a48070⟩]
def os : List (Nat × Nat) := [(407,0x1b6615007202000fe07c83a01cc0d806703041700a9043016408003a), (408,0x1af4d6384001fc0f907903a01ce0e106c032418e0b805001800b2019), (409,0x1c808003e41e00d806082e015208604081a00b203a), (410,0x1b0bd646a6f3742a012407242000fe07c83c81d00e106c034019c0c105c028810c0810388180032008), (411,0x1b66d8589202000fe07c83a81d00e106c032418e0c105c02200c0040), (412,0x4001f20f006c03041700a904302040d003a), (413,0xe404001f20f007503601820b805482180d003a), (414,0x7202000f907803601820b805482180d003a), (415,0x2000f907803601820b805482180d003a), (416,0xe404001e00e606c03041700a904302040d003a), (417,0x6a702000fd07403601a00c906082e01440a00430180080018), (418,0x4001fa0d806082e01520a204c8218074019), (419,0x7202000f006c03041700a904302040d003a), (420,0x3727b0b11803f81f80f004001c40d004f), (421,0x7202000f006c03041700a904c82180d003a), (422,0xdc9ec2f5e9ac707f03f01f00f0064831c100071034016409e019), (423,0x39010007803601820b805482180d003a), (424,0xdc9892038010007f03e01820b805002040e2060), (425,0x3727b0b11083f81f80f004001c40d004f), (426,0x10007803601820b805482180d003a), (427,0x6d982000fe07c83c41b00c105c02a410c03a), (428,0xa8446210007403601820b8054828810c03a), (429,0x8003601820b805482180d003a), (430,0xdb305c01e00e907083601920b805802a414008604001c40d4068), (431,0x6c03041700a904c82180d003a), (432,0xdc9ec2f5e9a9b0e403f81f80f807803a01c20d806b832415208003881a00b2019), (433,0x3601820b805482180d003a), (434,0x1820b805482180d003a), (435,0x6d9f6162a008003041700a905182200e2069), (436,0xdb384001fe0d806082e01520a20430204074030), (437,0xa802000ff06c03041700a9051026410c03a), (438,0x6d9c2000ff07c83c01b00c105c02a410c03a), (439,0x36ce10007f83c01b00c105c02a410c03a), (440,0x2000ff07c83c01b00c105c02a410c03a), (441,0x10007f83c01b00c105c02a410c03a), (442,0x36ce10007c83c01b00c105c02a410c03a), (443,0x1b6708003c01b00c105c02a410c03a), (444,0x36cc10007c83601820b8054826410c03a), (445,0x1b6615004001fc0f906c03041700a90430100074028), (446,0xdb30a802000fe07c83601820b8054821808003a), (447,0x6d9854010007f03e41b00c105c02a410c03a), (448,0x6e4f6160fe07e03e00e2069), (449,0x8003c01b00c105c02a410c03a), (450,0xd8584041c20c104301c40d2060), (451,0xdb383fc1b00c105c02a410c03a), (452,0x3fc1b00c105c02a410c03a), (453,0x6d9c1b00c105c02a410c03a), (454,0x1b00c105c02a410c03a), (455,0xc105c02a410c03a), (456,0x1fe0df06c03041700a904301a0092040), (457,0xd6388c43ac0f606f03601a00c105c028814008804301e4076037)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 407 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3fd1fc8fd67e53dd9e58f2476f3b01d70eb672338398e0c186072f89790bc45d92e196e0b6e5ab2cd1620b0455a2a594949844c025f926492845c22d113c8923c51dd0e647123871b28d846b83531898bd85e82ea1680b3857824812208b04081ed0eb068c09000c else (if page<2 then 0x669333d99aca064f3249918c8b643b1dd8c4c4c61db0d1858c2860fb0797c6be15edaf517a6bd25e6af0d76cbab5cf2de56eeb6b5adac615a2ac3534299d4c2a5752aa8f13429974b125712b695548aa3f91fa8fc47da3e91e08ec430a10105e82240ca05d02c7fb else 0x87fc3761a30ba84f41a60b704b824411a06d035819c0ca06303081640a2049023806bfe1f94fc57e23ee9f40f987c63e21eecf737aabd15e74f1b78a3c39de2eec774bba1dbeed976aba71cd4e677313971be0de86cab631ae4d3e69eb4f1a30d1768a3439a1ad0b)) else (if page<5 then (if page<4 then 0xa89d3d298f463a3051728ad4109fc4f367793ad9d64eaa74739d9be4dd659f2ce965cb1a5852b995c4ac25572a69524a72525284940ca024f3277939c9ba4cd264930c9824bf245921c8d646922b912483e41b1558a444ee27313389944c625d12d895c47e23d100 else 0xc1be0d7069832c1860bf03f81dc0e605b02580bc01dfa6f997a0bcede4af05780bbf5deeedd75ebaddd5aeab753ba4dd02e53728b93dc9ae2f70fb85dbcade16eab50da7acfb66fb33d96acb3657b295946ca164eb265926c355ffae956bab4d5a1ac855faafb52b) else (if page<6 then 0xd1ce8e346ba33d1968af445a20d0de86b427a12d08e83f41d9e9cf4679b3bd9cbcde66ef3739afcd766b73599abcd5669f3479a2ccee67333799acc2e6032e196fcb565972c994bc9564a724d924c7de3e31c18dfc6962fb14d86bc2be13f099848c21e0ef075838 else 0x69f34f7a7ad3ce9e34e7a6fd3769b74d9a6ad3469774b3a58d2be95b4a9a46d20e90347da3b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6728 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6728 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6728 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6728 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6728 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 5, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6728 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 389) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg389 : ∀ k : Fin 18, 6728 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 6781 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (389+k.val)-6728) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 407) : 6728 ≤ seedRef (i) ∧ seedRef (i) < 6781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-6728) := by
  have h := origin1Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6728 ≤ i) (hi : i < 6781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-6728) := by
  simpa only [show 6728+(i-6728)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-6728) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6781, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs389 : i < 389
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State2]
  by_cases h : i<6781
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6781 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6781) hj
    change Sat f (wantedMask (i-6781))
    rw [q]
    exact outGood f good _ hj
