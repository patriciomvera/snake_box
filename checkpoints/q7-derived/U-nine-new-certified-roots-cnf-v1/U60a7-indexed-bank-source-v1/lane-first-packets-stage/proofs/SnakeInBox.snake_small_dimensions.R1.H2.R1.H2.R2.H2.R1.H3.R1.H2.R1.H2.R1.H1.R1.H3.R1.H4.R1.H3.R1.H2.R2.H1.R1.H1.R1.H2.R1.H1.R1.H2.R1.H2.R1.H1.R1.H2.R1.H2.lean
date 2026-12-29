import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xdca69b800c004, 0x342d9bb15004a01500680180098010005, 0x64012005, 0x2a806402a005, 0x11404a005, 0xaa01e40b805802a814806a005, 0x2a813408a005, 0x35e9a9b06a033008a005, 0x33815c08e007, 0x6b2029c0ce037019c0b6007, 0x1b93cde03841b20c904301a00b60300148098048008, 0xa801500a3038816c070008, 0x1e009, 0xa603300b8050026812808800c, 0x1e00d, 0x11a00d, 0xa701b80bc050027812808c00e, 0xa703380dc05e028013c09400e, 0x13c05e00f, 0x11e00f, 0x5500b805802a8148088014, 0x5500e805c02a8148088014, 0x5500e805c02c01540a4014, 0x4c80e4032015, 0xcc03841b00b804c82200b2015, 0x12a015, 0x5580ec05e02c015c0a4016, 0x12e017, 0x4c02180b6018, 0xcc03601700a004c8250110018, 0x492018, 0x5500e805c02a8148088019, 0x3c81640aa019, 0x3c81640ae019, 0x58010007903881840b6019, 0x1a6c01d008803c01c, 0xcdd021803c01c, 0x337998d04f027003c01c, 0x337998d060828403c01c, 0xb601d, 0xb601f, 0xa0030010007902080dc05e020, 0xa2021, 0x146023, 0x19c08e027, 0x5580f206702d815c0aa027, 0x34017a0b805682a414c0a0047022005a028, 0x3b81d00b805782a81520a6047022005c028, 0x2a00b6028, 0xd402e01600a90530290110028, 0xcf466ec150028, 0xcf466ec162028, 0x4b2028, 0xdeb81b80d006702b811806e029, 0x36cc0a303881a80d2029, 0xd603b01600ad055029011802c, 0xd603b01780b005682a814802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x3881b409a02d, 0xcc05181c40b602d, 0x6b235361ac05e02c015a0aa05201c40da02d, 0x1a6e058810007402e, 0x2b80b602e, 0x6b817c0af055029811c02e, 0x6b81dc0af055029811c02e, 0x68533ce1ae07702f814602e, 0xd646a6c29c0ce03881b80b602f, 0x3881bc0ce02f, 0xb803c0100071034019c09e030, 0xb803c010007103701a00a0030, 0xa800e2031, 0x2d00b6034, 0xda03d01700b50590290128034, 0x1a40d0986d01e80bc05c02c8148034, 0x4ca034, 0x3c81d40aa035, 0x5e82d412a035, 0x7a82f416a035, 0xd20684c16c036, 0x5e010007903b01a00b0038, 0x34dda3f06002e808003a, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0xd3703000b6040, 0x4081c40c2041, 0x4081e40e2041, 0x5500e805c02c01540a4044, 0x18a045, 0x5580f206702d815c0aa046, 0xd7a05581ac079033816c0b0046, 0x6b2353614e06701b80b6046, 0x33815c09e047, 0x1a40ce047, 0x1bc0ce047, 0x1dc0ce047, 0x18e047, 0x1a9cd368320184048, 0xb604b, 0xe603b01b80d0066832811804c, 0xa804fc26412c092015c04c, 0x7301d80dc066832818804c, 0xd646a6c19804c, 0x1c40a204d, 0x6681c40da04d, 0xe703fc1a00cf065031811c04e, 0xe703b81bc0d0067831811c04e, 0xd646a6c19c04e, 0x4fe04e, 0x1c40a204f, 0x3881bc0ce04f, 0x9f819e04f, 0xa802e008003881b80d0050, 0x1c40c2051, 0x3a40f206d03581a6052, 0xb6053, 0xd7a6b1c1a8054, 0x3c81640ae055, 0x3c81840b2055, 0x3c81d40b2055, 0x35e9add0eb03d81bc0d8069033c192056, 0xd7a6b741ac056, 0x3c81840b2057, 0x3c81dc0b2057, 0x3c81dc0ce057, 0x66341c0079038819c0b6058, 0x1b2059, 0xba05b, 0xbe05b, 0x37262310f004001c20df06d03601ae0d004902280c005b, 0xdc9e6f331a1e008003841b00d006682800c005b, 0x1b930f004001b00d5068028c0c005b, 0x33760ea07303800c005b, 0xd4d835c1920c705181c40ce05b, 0xd605b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6828413205b, 0xcc6838414205b, 0x1b93080838418205b, 0x1b605b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x6d981d40e607203800d4060, 0xf003841bc0dc06c0340140060, 0xf003f41c20de06c0340140060, 0xf004001c20de06c0340140060, 0x26412e0920180060, 0x4081e40e2061, 0x9241c2061, 0x36cc0ea05181a80cc064, 0x3c81c40d2067, 0x1d2069, 0x1b6407503981c806a, 0x1da06d, 0x1de06f, 0x3729b6507903c00e4070, 0x1ea075, 0x1ee077, 0x1b9307c01f80f8078, 0x1f2079, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0x32c0b604f026012e086, 0x38c0e606b033818e086, 0x146087, 0x3b01a00bc05802b41540a40500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x12406601b00b8050026412c088, 0xd403e41920b805802a4146088, 0x7201b00d00648318188088, 0x7201d00d8068032418c088, 0x14608b, 0x11e08d, 0x33413a08d, 0x33415a08d, 0x1a208d, 0x8c41bc0be050027c12c08e, 0x33c13e08f, 0x33c15e08f, 0x146093, 0x7501e80d806a8348188094, 0x19406a0270130095, 0x2f413a095, 0x7581bc0d806b834818c096, 0x6b82dc132097, 0x7b835c16e097, 0x492098, 0x708364192099, 0x7e837419a09d, 0x5f82dc15e09f, 0x70837c19e09f, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6b741760a3, 0x1860a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x6d81ec0be05c02dc1640a6, 0x4b20a8, 0x7c83a41920a9, 0x4ba0ac, 0x1620af, 0x7f830417e0af, 0x7f83bc19e0af, 0x1a20b1, 0x4ca0b4, 0x3ec0fe07c03dc1cc0b6, 0x8741fc0fc07903a81b40ba, 0x8841fc0fc07903a81b40ba, 0x8b01fc0fc07903a81b40ba, 0x3f41ba0bd, 0x4041fa0bd, 0x3fc1de0bf, 0x4041fe0bf, 0x9703900e806c03401920c4, 0x6a83341920c5, 0x1c407203501980c5, 0x7581ec0de06c035c1a40c6, 0x6f833c1960c7, 0x77833c1960c7, 0x34419a0c9, 0x34419e0c9, 0x3841a20c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x1ca07503681980cb, 0x7083741aa0cd, 0x3dc0fe07803bc1cc0ce, 0x70837c1ae0cf, 0xe903c81a80d3, 0x3fc1ee0ef, 0x4041fe0ef, 0x5420f0, 0x4041fe0f7, 0x37ae141, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x43a197, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4581a9, 0x4421ad, 0x4581ad, 0x43a1af, 0x4521af, 0x4581af, 0x4381b5, 0x4421b5, 0x4581b5, 0x4581b7, 0x45a1c5, 0x4521c7, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4421cb, 0x4421cd, 0x45a1cd, 0x43a1cf, 0x4521cf, 0x43a1d3, 0x4421d3, 0x45a1d3, 0x4421d5, 0x43a1d7, 0x45a1d7, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521ef, 0x4421f5, 0x43a1f7, 0xa804b8258, 0x4fe25c, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x3729a6f, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0xd0a679c3580ec055029009a00d, 0x3841b20d6064828c0b6046, 0x8003f41d80d006782c015a0a3046016c072029, 0x1f40da03e01a80b805a828c128034, 0x3c414605b, 0x19806c03541700a303b016c08c018, 0xf004001b00d5067828c0c005b, 0x7802000d8066828c0c005b, 0x28c0b6049, 0xb805181b40ca05b, 0xcc03801aa0b805181e40ce05b, 0xcc03541700a303c819c0c205b, 0x8b41aa0b805181e40da05b, 0xcc03541700a303c81b40b602d]
def ts : List Step := [⟨0xcc035418e0b805181e40ce05b,36,0x28c01f4010807b00b8021c03100ff019c024009f813d012402880a2809f019e022006800d101a4025004480f00296018c0a48023005601540140027019a04f80a000d4⟩, ⟨0x6601aa0b805181e40da05b,80,0xd601b4071004601c802a404280f20258048808f811b02320468059014f00b400340348068016e02d40078038006e00e801c814e01e003bc0a6014b0102019004880c80194035404600fc02020338048013900a8033009f813d012404f002400f900c60524011802b00aa00a001380cd027c050006a00a0013a02880a2809f019e03400690094011202700a500d10110024c087814d⟩, ⟨0x68533ce2480ea06b01d80d806a83481880c005502900c002c,10,0x5e804f009c03780260038013200e801c803b⟩, ⟨0xf007503a41cc0e407183580d806a83401880a303c81b40ce05b,63,0x3ac04b006701e600f001e8151011a023c04a801c003c051c03e0021015601d003d805c010e018805900750122024c05600c80194034c06a808c01fe0338048013900a8033009f813d012404f00510145013e033c04400d001a2034804a008900c60524011802b00aa00a001380cd027c050006a00a0⟩, ⟨0x1b20d505181e40ce05b,25,0x7f01e0020006980a2028a027c067808801a0034406900940112018c0a48023005601540140027019a04f80a000d4⟩, ⟨0x3580ec06a831414605b,42,0x6814100d201a0074005a0102019004880c8019403f0067009002720150066013f027a024809e00a2028a027c067808801a0034406900940112018c0a48023005601540140027019a04f80a000d4⟩, ⟨0x1aa0b805181e40da05b,56,0x6e00e401e80ed01ba02e00a9015402a604b008c011c024a04800938107021004180a8010f029a024406400ca02720150066013f027a024809e00a2028a027c06780d001a4025004480630292008c01580550050009c066813e02800350050009c029403440440093⟩, ⟨0x1ac076034414605b,37,0x37007200f407680dd0170024406400ca02720150066013f027a024809e00a2028a027c067808801a0034406900940112018c0a48023005601540140027019a04f80a000d4⟩, ⟨0x18e0a303c819c0b6055,31,0x1ec02d808700c403fc0670090027e04f404900a2028a027c067808801a0034406900940112018c0a48023005601540140027019a04f80a000d4⟩, ⟨0x11888b03e81e00e706d03280d806a03401700a303c819c0b6057,71,0x38804b80e5013601b005c80b0018e02e805f0025017e012c0518016003205100248005003602380368000003401fc02f000800fc01dc02d8027010400a00408075026c024406400cb01a602300a000fe01fe03380480135026e04e402a00cc027e015409e00a2028a027c067808801a003440690094011202980ab807601a804f4049010a⟩, ⟨0x7d83c01d607c03981c20de06c035c1a40d00630280132060,6,0x6f80fa0182026007500c0⟩, ⟨0x11887801c20df06c035c1a00a3034019c0c005b,28,0x8c01b405480f5010602d005e00d50280035008080ce012004fc09e80920090028804f80cf0110034006880d20128022407c8145⟩, ⟨0x11887d83c01d607c03841b00d7069034018c0a3034019c0c005b,10,0x6100df01f4026007500c002b4034004700d3⟩, ⟨0xa802e007903881b80d0061,3,0x1c804d0073⟩, ⟨0x8c43ec1e00eb03e01b00d7069034018c0a3034019c0c005b,7,0x56c04a80880126033c06800d1⟩, ⟨0x35c0a303c819c0c205b,32,0x8402ec020006d008a0284023015c01340324065014001a804040670090027e04f4049004801f202740510145013e033c04400d001a2034804a0089⟩, ⟨0xd806a03401880b805181e40ce05b,49,0xf602ba04940af007b02b004b009901100250048809881140206047408d811e02320468059013f0118018c0a48023005601540140027019a04f80a000a6013a02880a2809f019e022006800d101a40250044815700ec035009e8092⟩, ⟨0xd105181e40ce05b,38,0x4d0046010c01b407780ee004802b008080ce012004fc09e8092009003e40318149004600ac02a8028004e033409f014001a802740510145013e033c04400d001a2034804a0089⟩, ⟨0x7603641a80b805181e40ce05b,89,0x2e015a02dc05d80d9007601980998033006800280020007000c005002600010004000c002806d00dc000002f0008005a050803d801c018603c4062008e00fe02000408075027404ec06400c90194034c06a808c0048014c056008a011603f807f80ce012004d409b813900a8033009f813c009003e40318149004600ac02a8028004e033409f0140013a02880a2809f019e022006800d101a40250044807601a804f40490160⟩, ⟨0x1b00b805182800f206702d815c0aa044,36,0x21202c008a801c003c012802480030032013405180000036005002c8008003401f803b805b0104020403a813c012802b006400cb011803f807f80ce012004fc09e8092⟩, ⟨0x3601700a305002640f205b02c0154088018,21,0x109022a0074025004900320134051801400b2020403a80c80196023007f00ce012004fc09e8092⟩, ⟨0x19907c03841bc0d806b83501a00c60518280132060,11,0x56407b012c026404a00928107020a041806800d2⟩, ⟨0x6601c20d805c028c13207902d81640aa044,12,0x2a006003c808100ea023007f00ce012004fc09e8092⟩, ⟨0x7083781b00d706a034018c0b805182640f207603401800b6044,32,0x25c026008a80a9009401440248017003201340518163002801640b28164010201d406400cb01fc04080670090027e029803b00d4027a024804700d3⟩, ⟨0x1c20d806a033c1700a303c819c0b6047,70,0x7d00e000f4026004b80f6025c04900940115022601280248019009a028c00a001f004000700b3015c00c0018404080750158032006580cc01fc0404067009001f2018c0a48023005601540140027019a04f80a0009d0144051404f80cf0110034006880d2012802240ab80f500f6058804700d300b4057c0b0007601a804fc09e8092⟩, ⟨0x6bd35ba22d07b03c81bc0d806a033c192056,4,0x1ec01e80930129⟩, ⟨0x7801c20d806a033c1700a303c819c0c005b,71,0xa8014804700a0011406b0043022c04480b400fa01f0039802b00a8011e02a40538098012e022804581360122032406580d501f60404067009002720150066013c009003e40318149004600ac02a8028004e033409f0140013a02880a2809f019e022006800d101a4025004480f500f6058804700d300b4057c0b0007601a804fc09e8092⟩, ⟨0x3841b00d406782e014607903381800b604e,57,0x6c017403dc05500df02cc030805200c000f403d809901040250048c092812a025a04ac0b480ac00c60524011802b00aa00a001380cd027c0500053009d0144051404f80cf0110034006880d2012802240ab80f500f6058804700d300b4057c0b0007601a804fc09e8092⟩, ⟨0x1c20d806a033c1700a303c819c0b604e,30,0xb1801c004401e004d016a011c02b00698100019c024009f80a2028a027c067808801a003440690094011201d806a013d012401680af8160⟩, ⟨0x1c00a303c819c0b6055,18,0x3c007f010c034c01200ac0050009c0510145013e033c04400d001a2034804a0089⟩, ⟨0x6c035019e0b805181e40ce05b,51,0x2bc05b803d025e00fc06c803b02d20048009813400b005700080071008c01c0037816b02ce020802a80640278023007e8101019c024009f804801f202740510145013e033c04400d001a2034804a008902c002380b6007601a804f404900d3⟩, ⟨0x4520f007303381820af055029811c02e,6,0x7a00db008401040980111⟩, ⟨0xb805181e40da05b,71,0x340340084025a05b80290040001c004c02c00a900880570008804600e001bc036816d011c05b002d015f02c2058003b0155013a02080408064027004d804880c90194034c06a814001a803f007e8101019c024009a813702720150066013f027a024802a813c0090028804f80cf01a0034804a008901f20514050009c029403440440093⟩, ⟨0x7c83b01b00ce05c028c0ce05b,63,0x2cc0ab011d021c043408600b101b0036800080400000017c016006200180110004805d002201c0037806d0104019009d013b0118009002980ac011404f004580fd019c024009f813d01240120051009f019e022006800d101a4025004480f9028a018c0a48023005601540140027019a04f80a000d4⟩, ⟨0x25d11683601a00b0051823810205b,35,0x15802b8026029002b809700270050034c0460135026e04e402a00cc027e04f40490055027802dc06c803d007602880a2809f019e022006800d101a4025004480a9⟩, ⟨0x9741f20ec06c033c1700a3040816c05c008,50,0xa180e201ca002c0180042008202c4089010d02e202a404800c901940230066013f027a024807c80ee00c60524011802b00aa00a001380cd027c050006a00da0176010005b80d9007a00ec0510145013e033c04400d001a2034804a0089⟩, ⟨0x3601700a303681a40b602e,75,0x19407600e3016600f805b803c007a038408e8120021c036401d80dc021a0430099802f006200c801a0036013c024006400c90194023001200ac026e04e402a00cc027e04f4049013c01f202880a2809f019e03400690094011203b80318149004600ac02a8028004e033409f014001a8036805d804002e002940b780d50114022c04e014a01a2022004980a0⟩, ⟨0x4b822d06c03501700a303701b40b602e,84,0xca031405b0025018c038402800ec01ca00d4021004100d401ec08800e9010e0188085810c01ce02cc05880d801ae00d009981360122032406500d3019c02400460135026e04e402a00cc027e04f4049013c01f202880a2809f019e03400690094011203b80318149004600ac02a8028004e033409f014001a8036805d804002e002940b780d50114022c04e014a01a2022004980a002e604740908117⟩, ⟨0x22d06c03501700a303701b40b602e,56,0x12a023803980ae00e402dc01e817101b200ec0ba00d3011804040670090027e04f404900f90144051404f80cf01a0034804a008901dc018c0a48023005601540140027019a04f80a000d401b402ec0200170014a05bc06a808a011602700a500d10110024c0500173⟩]
def os : List (Nat × Nat) := [(335,0xcc035418e0b805181e40ce05b), (336,0x6601aa0b805181e40da05b), (337,0x68533ce2480ea06b01d80d806a83481880c005502900c002c), (338,0xf007503a41cc0e407183580d806a83401880a303c81b40ce05b), (339,0x1b20d505181e40ce05b), (340,0x3580ec06a831414605b), (341,0x1aa0b805181e40da05b), (342,0x1ac076034414605b), (343,0x18e0a303c819c0b6055), (344,0x11888b03e81e00e706d03280d806a03401700a303c819c0b6057), (345,0x7d83c01d607c03981c20de06c035c1a40d00630280132060), (346,0x11887801c20df06c035c1a00a3034019c0c005b), (347,0x11887d83c01d607c03841b00d7069034018c0a3034019c0c005b), (348,0xa802e007903881b80d0061), (349,0x8c43ec1e00eb03e01b00d7069034018c0a3034019c0c005b), (350,0x35c0a303c819c0c205b), (351,0xd806a03401880b805181e40ce05b), (352,0xd105181e40ce05b), (353,0x7603641a80b805181e40ce05b), (354,0x1b00b805182800f206702d815c0aa044), (355,0x3601700a305002640f205b02c0154088018), (356,0x19907c03841bc0d806b83501a00c60518280132060), (357,0x6601c20d805c028c13207902d81640aa044), (358,0x7083781b00d706a034018c0b805182640f207603401800b6044), (359,0x1c20d806a033c1700a303c819c0b6047), (360,0x6bd35ba22d07b03c81bc0d806a033c192056), (361,0x7801c20d806a033c1700a303c819c0c005b), (362,0x3841b00d406782e014607903381800b604e), (363,0x1c20d806a033c1700a303c819c0b604e), (364,0x1c00a303c819c0b6055), (365,0x6c035019e0b805181e40ce05b), (366,0x4520f007303381820af055029811c02e), (367,0xb805181e40da05b), (368,0x7c83b01b00ce05c028c0ce05b), (369,0x25d11683601a00b0051823810205b), (370,0x9741f20ec06c033c1700a3040816c05c008), (371,0x3601700a303681a40b602e), (372,0x4b822d06c03501700a303701b40b602e), (373,0x22d06c03501700a303701b40b602e)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 335 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3c99deceea76d39e1ce8e6c7333959bacd626943491a34ce66653279930c7c63d2dd1578a264fa266127093449724991f48ea47323190a88183e21df8e6870e3861b18d4c6a234f1930c385e22eb1688ae055223710f881c3861be09284782140e204981b80bc017 else (if page<2 then 0x5ebaf4d79ebce5e52f1d770bb75da2ec1742b9b5bf2dad6c2b515a52d15684b3759a2bd95d2ae056d2b51580a8b52a290d484a4152028dd44aa22510a8713ee9d24e3a6392208fb47ba35115288643fa1d50d285942a20f905880f3fa9fb8fa07cf3dc9ec4f6079b else 0x7d0be4df02f6a7ab3d39e7cf36796bc8de32f0576b3b3dd72eb37533a95d40e8272338d5c34e14706b821beadf46f735fdaf6d736abb541a58ce366e3301964cab655329d90ac6162fb1698b2c52627b11d888c4362030fd878c33618b08d842c1f60f3069832bee)) else (if page<4 then 0x9f24f767a13c99d4ccfe6653319984aca54129a949ca0a4ed27393849b64d925692ac92246f22e91147ae3d31e18ef470e3811bf8c9c5f22d71608ae4562277127883437a1610ae855c2a61510a6852c2921470a2850427a13b09c836c1860a10287ff3f89fa4fc1 else (if page<5 then 0xaa8553ea9d54baa3550aa83540a9fd4faa7951aa8b53f69f14eea6f53769b94dba6d536698b4c1a5e52e696d4b5a5952be95b4aaa52528a9434a0a4fd27a93b49aa4ad1e28e546fa37519a8cb462a3051768a9451a28510e885441a2050fe87d438a19d0ae82d3fd else 0x613f097847c236117085832c0e605affb7dfbcedcaae49551))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 1, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5474 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 321) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg321 : ∀ k : Fin 2, 5899 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 5945 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (321+k.val)-5899) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 323) : 5899 ≤ seedRef (i) ∧ seedRef (i) < 5945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5899) := by
  have h := origin9Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5899 ≤ i) (hi : i < 5945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-5899) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5899+(i-5899)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-5899) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg323 : ∀ k : Fin 1, 6021 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 6059 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (323+k.val)-6021) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 324) : 6021 ≤ seedRef (i) ∧ seedRef (i) < 6059 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-6021) := by
  have h := origin12Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6021 ≤ i) (hi : i < 6059) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (i-6021) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6021+(i-6021)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt12 (i-6021) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg324 : ∀ k : Fin 1, 6095 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 6130 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (324+k.val)-6095) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 325) : 6095 ≤ seedRef (i) ∧ seedRef (i) < 6130 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (i)-6095) := by
  have h := origin14Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6095 ≤ i) (hi : i < 6130) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh14) (i-6095) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 6095+(i-6095)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt14 (i-6095) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg325 : ∀ k : Fin 1, 6130 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 6163 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (325+k.val)-6130) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 326) : 6130 ≤ seedRef (i) ∧ seedRef (i) < 6163 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (i)-6130) := by
  have h := origin15Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6130 ≤ i) (hi : i < 6163) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (i-6130) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  simpa only [show 6130+(i-6130)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt15 (i-6130) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg326 : ∀ k : Fin 2, 6163 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 6191 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16) (seedRef (326+k.val)-6163) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 328) : 6163 ≤ seedRef (i) ∧ seedRef (i) < 6191 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16) (seedRef (i)-6163) := by
  have h := origin16Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 6163 ≤ i) (hi : i < 6191) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16) (i-6163) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  simpa only [show 6163+(i-6163)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt16 (i-6163) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg328 : ∀ k : Fin 7, 6191 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 6224 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh17) (seedRef (328+k.val)-6191) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 335) : 6191 ≤ seedRef (i) ∧ seedRef (i) < 6224 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh17) (seedRef (i)-6191) := by
  have h := origin17Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 6191 ≤ i) (hi : i < 6224) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh17) (i-6191) := by
  simpa only [show 6191+(i-6191)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt17 (i-6191) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6224, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State17) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs324 : i < 324
  · by_cases hs321 : i < 321
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs323 : i < 323
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs326 : i < 326
    · by_cases hs325 : i < 325
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs328 : i < 328
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin17Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 39 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh18) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 39, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<39) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<39) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State18]
  by_cases h : i<6224
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6224 < 39 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6224) hj
    change Sat f (wantedMask (i-6224))
    rw [q]
    exact outGood f good _ hj
