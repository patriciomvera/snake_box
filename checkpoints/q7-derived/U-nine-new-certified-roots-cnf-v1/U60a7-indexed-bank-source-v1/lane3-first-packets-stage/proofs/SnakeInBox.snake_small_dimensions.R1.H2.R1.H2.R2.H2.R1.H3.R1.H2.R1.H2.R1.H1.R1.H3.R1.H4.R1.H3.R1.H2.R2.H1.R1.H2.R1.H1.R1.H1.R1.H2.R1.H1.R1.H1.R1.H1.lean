import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x34280ae05100a404e004, 0x37ae05502480d405a005, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x9402a00f206801a80b4052008, 0xa2009, 0x6f5c0b803c010007402800c, 0x12c07883b419a03c01800b404800c, 0xa200d, 0x4b815c06e01f00bc04c00e, 0xd0a679c25c0ae03700f804c00e, 0xa200f, 0x6f5c0b8035016808003a014, 0x2a8074032015, 0x1c80d4032015, 0x2a80d403a015, 0x12a015, 0xcdd026010c018, 0xcc02e014009904b0250110018, 0xcc7030c130018, 0x492018, 0x3645b0b0b003801000790388178040019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x3c80e406a019, 0x3c8104072019, 0x920132019, 0xcdd021803c01c, 0xcdd663413801c, 0x9602b00fa06501800b404801d, 0x3e80f405a01d, 0x3e81740aa01d, 0x13a01d, 0xcdd663413c01e, 0x3f810407e01f, 0xa003000fe07102080e005e020, 0x50018008002080f8070020, 0x50018008002080f8078020, 0xb0038010006102f01540a0020, 0xb0038010006102f01600a0020, 0x1800a20430184044021, 0xa2021, 0x33d00a80510218050022, 0xcf466ec144022, 0x186023, 0x1a80b4052025, 0x3280b4052025, 0x1c80d4052025, 0x3380bc052027, 0x4b2028, 0x3c80e406a029, 0x3c8104072029, 0x25c03c8180072029, 0xbc02000f207603a01a0082029, 0x9702900790308124088029, 0x1b0b06181a4092029, 0x25c0bc030010007903b01d0092029, 0x25c08003fc1e20d0066830c1600ad05481c0098029, 0x25c0bc02000f207603a01a00c0029, 0x7482a414a029, 0x7482e4152029, 0x960152029, 0x3581aa05e02e81600ae056829011802c, 0xd0a679c15802c, 0x4ba02c, 0x17007802000e2068032814006002d, 0x500180079030810406a02d, 0x5c010007103701a009a02d, 0x3e81c40da02d, 0xd0a679c15c02e, 0x3f81bc0ce02f, 0xb802000e206e03601a00a0030, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0x2580b803c010007d03881a00a0030, 0xa2031, 0x4040e2031, 0xa800e2031, 0x3535a4005d02d0074034, 0x690342624805e82740c0034, 0xd20684c168034, 0x4ca034, 0xcdd046013008602c0144070035, 0x3c8104072035, 0x3c81d4072035, 0x3c81d40aa035, 0xd20684c16c036, 0x5001800710308104078038, 0x5e00fa079033815c092038, 0x2f007903981a00b0038, 0x5e00fe07903a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x172039, 0x68fc1900c005d012008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x9740da03d, 0x17a03d, 0x1fc0de03f, 0x2040fe03f, 0x26412e09200c0040, 0xe004001820b505682a4140040, 0x7002000c105e02dc140040, 0x4081f40f2041, 0x4081fc0f2041, 0x1b40ca045, 0x6a68190048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0xa804c825812402b80a2049, 0x3c81640aa049, 0x3c81840b2049, 0x3c81a40ca049, 0x3c81a40ce049, 0x12e01e40d2049, 0x1ac8067033009c04c, 0x358c0ff07883841900c303801800a204c, 0x1900c304c01e40a204c, 0x4001d80e106e036019a0c405002300c004c, 0x8003c41dc0cd06182b40e004c, 0xe603701a00cd065031011804c, 0x35a0ec07203681a00ce066832011804c, 0x4600ec07203681a00ce066832011804c, 0x3980f1066830c15a04c, 0x7301fa0f1070833418604c, 0x7302020fd070833418604c, 0x7301d80dc066832818804c, 0xd646a6c3980ec06e032818804c, 0xd646a6c19804c, 0x1c40a204d, 0x35e9a9b070837c0ac04e, 0x4001dc0e106f03701a00cf06182800c004e, 0x8003c41d80cf06182bc0e004e, 0xd646a6c39c0ee065031811204e, 0x10e83f41c20cf061827011c04e, 0xe703781a00cf065031811c04e, 0xa804c8258124033015c04e, 0x39c0f1067830c15e04e, 0xe703b81bc0d0067832818c04e, 0x1ac8d4d87381dc0de068032818c04e, 0xd646a6c19c04e, 0x1840a204f, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x3f81c40de04f, 0x12c05c01e008003c81c40ca050, 0x1c40c2051, 0x1fe0e106181e40e2051, 0x34820f0064030c174051, 0x7f8360186051, 0xd630330190051, 0x1a2051, 0xd7a6b1c1a8054, 0x3c81d40ca055, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x3f81e40ee057, 0x5e010007903b01d00d0058, 0x1b2059, 0x1ba05d, 0x1fc0de05f, 0xf003f41f20e106c0334140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xd916c2c1c0060, 0x8083841a2061, 0x8083841b2061, 0x8083841be061, 0x9601c2061, 0x9741c2061, 0xd85830c0cc064, 0x36160c303e01c40de064, 0x3c81c40d2065, 0x3e81c40da065, 0x1d40da065, 0x1b0b07301f80f8065, 0x3c81c40d2067, 0x1dc0de067, 0xe6067, 0x3f81e40ee067, 0x6c8c18606a, 0x18606b, 0x1f40ea06d, 0x1fc0ee06f, 0x2040fe06f, 0x1de06f, 0xdb387c02000ec074038415a070, 0x6d9c162070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x7c02000f107703b01a0070, 0x1b0b07803981c8070, 0x542070, 0x4081fc0f2071, 0x8083c4162071, 0x8083c41d2071, 0x8083c41de071, 0xa801e2071, 0x1b6707e03c80f8072, 0xfe073, 0x3727b0b07c03981c8078, 0x6d9c1f0078, 0x1f2079, 0xfe07d, 0x1fa07d, 0x1fe07f, 0x202081, 0x11083d01b80d806a8288114086, 0x4b8221078837019a0c40510248118086, 0x186087, 0x8c41a00b00500238118088, 0x2a4132089, 0x324132089, 0x18608b, 0x8c41b80bc050027412808c, 0xd603b01780b005682a814808c, 0x11e08d, 0x2b413a08d, 0x33413a08d, 0x37413a08d, 0x33415a08d, 0x27c12e08f, 0x2bc13e08f, 0x33c15e08f, 0x77837c19e08f, 0x186093, 0x5a8274132095, 0x37413a095, 0x492098, 0x384142099, 0x5c82d4152099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0xcdd663413c09c, 0x3b80fc06e835019809c, 0x7e82f416a09d, 0x37417a09d, 0x70837419a09d, 0x7e83841ba09d, 0x3bc0fe06f835819c09e, 0x70837c19e09f, 0x92438010006082f01700a0, 0xcdd66341c20a1, 0x1860a3, 0x5a82b41520a5, 0x7a01f00e907303901900a8, 0x4b20a8, 0x9601620a9, 0x6a815c0ab, 0x3d80fc07683901980ac, 0x4ba0ac, 0x7e82f416a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x3dc0fe077839819c0ae, 0x7f83c41de0af, 0x4ca0b4, 0x7e830417a0b5, 0x7e83e41ea0b5, 0x36ce0bb, 0x8842000fd07a03b01b80bc, 0x1b6708083c81c20c1, 0x8083f41c20c1, 0x8083f41e20c1, 0x18a0c3, 0x18e0c3, 0x73c1f00f006c03401920c3, 0x1c807403601920c3, 0x1960c3, 0x3a80f406e03601aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x7a01f00f007483981c80c8, 0x7e83841ba0cd, 0xdb38a803e010007e83c41d00cd, 0x7e83c41da0cd, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3e80fc07c03d41c80d4, 0x7c83841b20d5, 0x4041fa0dd, 0x3fc1de0df, 0x1b6708083c81e20e1, 0x8083f41f20e1, 0x8083fc1f20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x4041fa0ed, 0x5420f0, 0xdb383f81f80f2, 0x4041fa0f5, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x462199, 0x4401a9, 0x4621a9, 0x4421ab, 0x4621ab, 0x4421ad, 0x4421b3, 0x4421b5, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4401c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4501d5, 0x4421dd, 0x43a1df, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4581e9, 0x4421ed, 0x43a1ef, 0x4581f1, 0x4421f5, 0x9704b0248, 0xa844b8248, 0x9744b2249, 0xa804b8258, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0x3725b67, 0xdb, 0x8c02600b005700f8064028008, 0x1bd712401f40c0055010007402800c, 0xd2066343500e805c02c015a0a204400d0050022, 0xd4d030008003a, 0xd8583f818607e, 0x1b0b06181e40d2029, 0xd85ea681860a8034014407002d, 0x25c07001e4072029, 0xd858324186051, 0x4001fa0f107083781a00cd06182b4140060, 0x1b0b078830c130051, 0x3481a130da03d01780ad0548264128034, 0x6d03641ac0d506a03300f405e02e816a0b005702b41520a004c8250118035, 0x11803c81600ae05502880d403e019, 0x6c2f3740f1067830c15207803801800a204e, 0x6d9f374100070835419e0c304c81800a204e, 0x3617a9b078830c0a204d, 0x6d9c1e20e1068033c19a0c305682640e004c, 0x6d9c1fe0e106182640e2051, 0xfd078838419e0cd061823409c04c, 0x2000f107703b01a00cd06182300e004c, 0x3617a9b078833c186051, 0x36cf9ba12e03c41c20df067033418609903801800a204c]
def ts : List Step := [⟨0x36cf9ba07883841be0ce066832018609903801800a204c,36,0x1b2036807280fd01ee03c0077807c023e0480083012f02ba05680ae0155024e05300a4808000fa020407181040204060808b0110022e027406380c202500464076016b⟩, ⟨0x1bd712e86b03300ec07482c01540a9050026412c08c02e014405201d,14,0x800060024019400d80de02c200f401e003e001000a808100da⟩, ⟨0x19805c0280132096044015403a015,3,0x480068010⟩, ⟨0x6f5f481a130d603b01600ad05502a411805c02880b403a014,8,0x1bc03f00328051000c0030004002a⟩, ⟨0x3617a9b12e83c4186051,76,0x1da01440c2800f030c039006c80da01e2007407e809e01ea029408000f001dc030c0550107013605740ad0158027604fc097814c0296020003f807d02ea020407181040204010408d0164023804b004e8168018404a008c80ec030600b00b2816700c201c0031810b01f600b405580bb017802500498092030202180b4811d02f805d80ba012b0230045c08b016b⟩, ⟨0x6c2f5360fc078830c0a201d,62,0x34001400a401ac006800f00b80018050001f0040033402d003502e2033c04f004001e003b8052003a013604bc08e013a025805a8004002a013a05d80b4008602f803080b3806100e005d0031810b025002ac04980bb017804ac08c0117022c046401900fe02c4061c0638094012406040b4811d⟩, ⟨0x4001fa0f107083781a00cd06182800c004c,5,0x158029602a8041011f⟩, ⟨0x1b0bd4d83c4186051,44,0x2ae035c05500e101ea00740c40189030e060c016016501d804a00b380ab00c20250049807001240604043017c01b0044007400fb0232046801680bb017805a408e8063021604ac08c0117022c02740ba0176⟩, ⟨0x2000e106f034019a0c305002740c004c,8,0x294055c03f00aa01c203d40880114⟩, ⟨0x6c2c1e20de06e0334186051,67,0xbc058800700b2007c066805a006a00c803c01620080040804200810294055c05501100228047009a013a0258013000400c701480284077807a00e4047406780f0013604bc0c4816a003a062c07601760250046405580bb017801bc038806e02e80274016016502ce01880c5010b00c604ac08c0117022c03ec016811a⟩, ⟨0x1b0bd0a0a801f80c305601e40c005802b812406001d,21,0x1e005e02c402c80cd00b400d4019007802c401000810119023804ac08c0134027404b008b8116⟩, ⟨0x12e04001fe0f106803341860b005682a40e004c,4,0x6400e80b100c7⟩, ⟨0x36160f106f0334186051,79,0x3b40288185001e0618020818e01c8036406d00fd018204000ae815a027604fc083814c010001fc03e817d0102038c082018d014a0630078801d0316033c050809e01e003bc07700a400f4026c0978189023404740b2011c025805a8026009d00de031c06100720250046407600ab00e201b80ba00bb017805d8016016502ce01880c5010b00c604ac08c0117022c03ec016816b⟩, ⟨0x1b0b0788334186051,45,0xd901ce03680a6818001fc05fc041012102c404bc081012202fa060c0c7809d00e001bc06380c200e404a008c80ec015601c40370174017602f00bb002c02ca059c031018a0216018c0958118022e045807d802d⟩, ⟨0x361625c07e83c4186051,71,0xc40048046011e05400a280f9021201a00b7806c00ce02fc02e80ba01da02c40288052013e015802d8074006a05e801c00fe006405880b2011c026a04e8096000b018e01c8076009e02f601e40378169005805940b380620216018c07d802d025002ac05d80bc023201c4038006e031405d80958118022e045808e809c032005d00b80131⟩, ⟨0xd85e8501860ae03f81e40d005802a80e005200e,16,0xce002802e8031008e02e8058809f00b604d409d012c022e0458023011c⟩, ⟨0x4001fa0ec070833c1860c105a82c015c0ad054828009c040,12,0x118038006f80de0200050009f0143028801a408180fc⟩, ⟨0x6c2f53410007e83b01c20cf06182c015c0ad05482800f2055027012405200e,18,0x278033032605bc01a01920070059c031010b00c604ac08c0117022c05c00988074⟩, ⟨0xd4d69004b010007e83b01c20cf06182c015c0ad05482800f205102480e8072034,12,0x32605bc00d001400e601440290164023801c00638072⟩, ⟨0x6a6b48025808003f41d80e1066030c1600ae05682a41400790288124074039,15,0x4200c9808e02de005002a0019032a031c039007900de05a408e8070⟩, ⟨0x1b0b06181e40d2049,3,0x2c403b8076⟩, ⟨0x36160fd078830c152051,61,0x19302de01b002e80ba0162014404f805600b6065c0cb0032032801d00bd0164023804e8096000b018403b004f017b005805940b380620216018c07d802d02ec02700b8013101140414081019100f206400378169023a01c009400ab00e202ec05e012b0230045c08b011900e401b80c50174⟩, ⟨0x2500ae05401e40d005102480e405a029,9,0x730028014800c0004000a031c03900fe⟩, ⟨0xd4d69004b010007e83e41d80e106c033c1860ae05682800a204901d00e4068029,31,0x3e007880a901ec05640860146028801a80b78057002e005800a0103021401cc02880520234059008e009d00e2031c039002c02ca059c07d802d⟩, ⟨0x1b0b07e83c4186051,56,0xc0008030033403c0068019902e400e001580fe0330022808281020082064406c013302580130002807201d802780bd807900de05a4016016502ce0188085806301f600b409400ab017602f008c807100e001b80c501760256046008b8116023a02700c80174⟩, ⟨0xd8583c4186051,102,0x10000005c000401f8033007800c8039810802f00050073017901b205dc06d001c01fa040407a00ea01c4008406200c5024803c80ae815a027a04ec0af015b02a805080a08140027c065c0a88152029e033c0508089012003c007780a40246048804d812f033602780bd80790138064001600ec0250059405580c2018e059c037807100e001c8031006e031405d806c00fb0222045008c802d017602f00b2011c02d204740998132025805a8031810b0256046008b81160098001404e8174⟩, ⟨0xd7a6a6c3c017808003841b80d005002000fe079034018009c038,6,0x51005d0110029005500a8⟩, ⟨0x1e107e83841a00cf066830c09c04c,10,0x4600e101be01f80a5015602ae044008a011f⟩, ⟨0x361610106181e40a2038,55,0x23407c00e600440118011814e004800940a48060010604380888114023405980b2011c026c04b0031802a013a02180438092012801b80390169023a00b00b28167013405d008580fb005a04bc08c812b023003200b800990156026005d80bc018c067008b0117⟩, ⟨0x1b0b06181e40e2069,3,0x2c405980b7⟩, ⟨0x1b0b06181e40a2038,41,0x19d033e04e809600fa005805940b3809a021603ec016811a023e03200b8019e025e026408c812b023002480430169023a01b803901740156026005d80bc0128021c04e81a0018c067008b0117⟩, ⟨0x1a9bd2005e02000fd070834018609904001fc0f20680300138098039,33,0xdd01e603a40a6805100fc015407080a301e2028807c0088014802a805401100228059008e00fa005805940b380fb005a046808f819e012402180b4811d⟩, ⟨0x1b0b06182a40f2051,58,0x81016e01fe058808f003202b404f402a0034029805340300083021c068802f81a10340032006d0170025e01ec04c80d101f6046408d002d02cc059008e013a0258018c04e812e0134042c0958118012802ac04c00bb017802180438169023a01b803900c60338045808b8174⟩, ⟨0x1b6708083e41e40e1,3,0x4bc0950129⟩, ⟨0x1b0b07e03e4186051,53,0xb1017202d8066816d001a007404f001101d6062c092817e0244026c06a012f01b004b0004002a013a02180438092012805a408e816800dc01c807d002c02ca059c04d0174021603ec016811a034802ac04c00c6033802ec05e012b0230045c08b0119⟩, ⟨0xd8583e4186051,61,0xe00a6014006e814d002001f80b600e1004403c400880eb01f0022007800a40154029c0cf011f034a069006c0110022804640b2011c026404b0002809d010c021c049009400dc01c80b4811d01f400b00b28167013405d0085812b023003ec01680ab013003180ce0116022e02ec05e011a⟩, ⟨0x6c2c186051,46,0x870060034400d0064002b02e004bc0d181a1034001ec04c80cf034c02ac03701650128021c04c007202ce031804d019c02e8027406c00fb023200b405d80bc02cc059008e013a025805a8031810b0256046008b8116⟩, ⟨0x6c2c1fa0f006182000f2060,23,0xec0208032017c02d4021009702e002c809880d30274012402501a0027204b00d3804e018c045808b812e⟩, ⟨0x36160e603f01c40da065,2,0x5a00b6⟩, ⟨0x36160f006182000f2060,28,0x6400ec02080bd008a012c05c00b2016206a406a012f0350046409581180274012402501a0027204b00d3804e018c045808b812e⟩, ⟨0xd8589701e00de06c03401860c004001e40c8029,36,0x2240244030016f006c00e405e80b8012a02c80588111022805a408e816602c8047009d0063021604ac08c00d10092030002501a0027204b00d3804e018c045808b812e⟩, ⟨0x1b0b0808384186079,49,0x112012201800b78036017c025801b81a900da02d40d58032015802b805680b0015e06a8060004a0092068002700c6025c04340940111022804640b4811d02cc059008e0137027204e80960063021604ac08c0117022c069c06880d5⟩, ⟨0x6c2c2020f006181fc0f2071,22,0xb9805e008200c805a8042012e02c805f004a009204e409d012c022e04580d380d5035803480d0004d⟩, ⟨0x36ce0f407403701b00c30600150090040,16,0x1ac051c04f011302d001800b780d801b803ec08e816602c80470031810b⟩, ⟨0xdb3ea6c1e80ee07403701b00c305c02c015a0540270120068028,21,0x16e00c2022c089814f028e04f006b009e02d0036006e00fb0222045008d002d02d20474031810b⟩, ⟨0x1b6707a03b81d00dc06c030c1600ad03c815009c04802080e4068018,18,0x9e816e0290036c089801300c401b80b181af0068017c07d811a023600b4031810b⟩, ⟨0x6c2c2020c303f81e40e206f,45,0x250360010c0d701020082058003a80a4002800a00138015014c019804b0136027004b00d380d5024c04c006480ca01960330014810f035a033406901190256046008b8116019c036007d80ab035802ec05e002d⟩, ⟨0xdb3ea681d00d806182e01600ad02400d0050018,15,0x4f40b7014801b6044c009806200dc058c07d811a023600b4031810b⟩, ⟨0xd858a842020fd074030c1800b003c81c40dc05e,51,0x54c08a814b013c02140b401b20068017c02c0044008601900810041035c058003a80a4002800a00138015022004500b4811d0256046009b0138025a0498098002901b003ec05581ac017602f00168048009a069c09c812c022e045806a81a0⟩, ⟨0x2580a00300100079036810407c020,6,0xaf801400c800680130025⟩]
def os : List (Nat × Nat) := [(387,0x36cf9ba07883841be0ce066832018609903801800a204c), (388,0x1bd712e86b03300ec07482c01540a9050026412c08c02e014405201d), (389,0x19805c0280132096044015403a015), (390,0x6f5f481a130d603b01600ad05502a411805c02880b403a014), (391,0x3617a9b12e83c4186051), (392,0x6c2f5360fc078830c0a201d), (393,0x4001fa0f107083781a00cd06182800c004c), (394,0x1b0bd4d83c4186051), (395,0x2000e106f034019a0c305002740c004c), (396,0x6c2c1e20de06e0334186051), (397,0x1b0bd0a0a801f80c305601e40c005802b812406001d), (398,0x12e04001fe0f106803341860b005682a40e004c), (399,0x36160f106f0334186051), (400,0x1b0b0788334186051), (401,0x361625c07e83c4186051), (402,0xd85e8501860ae03f81e40d005802a80e005200e), (403,0x4001fa0ec070833c1860c105a82c015c0ad054828009c040), (404,0x6c2f53410007e83b01c20cf06182c015c0ad05482800f2055027012405200e), (405,0xd4d69004b010007e83b01c20cf06182c015c0ad05482800f205102480e8072034), (406,0x6a6b48025808003f41d80e1066030c1600ae05682a41400790288124074039), (407,0x1b0b06181e40d2049), (408,0x36160fd078830c152051), (409,0x2500ae05401e40d005102480e405a029), (410,0xd4d69004b010007e83e41d80e106c033c1860ae05682800a204901d00e4068029), (411,0x1b0b07e83c4186051), (412,0xd8583c4186051), (413,0xd7a6a6c3c017808003841b80d005002000fe079034018009c038), (414,0x1e107e83841a00cf066830c09c04c), (415,0x361610106181e40a2038), (416,0x1b0b06181e40e2069), (417,0x1b0b06181e40a2038), (418,0x1a9bd2005e02000fd070834018609904001fc0f20680300138098039), (419,0x1b0b06182a40f2051), (420,0x1b6708083e41e40e1), (421,0x1b0b07e03e4186051), (422,0xd8583e4186051), (423,0x6c2c186051), (424,0x6c2c1fa0f006182000f2060), (425,0x36160e603f01c40da065), (426,0x36160f006182000f2060), (427,0xd8589701e00de06c03401860c004001e40c8029), (428,0x1b0b0808384186079), (429,0x6c2c2020f006181fc0f2071), (430,0x36ce0f407403701b00c30600150090040), (431,0xdb3ea6c1e80ee07403701b00c305c02c015a0540270120068028), (432,0x1b6707a03b81d00dc06c030c1600ad03c815009c04802080e4068018), (433,0x6c2c2020c303f81e40e206f), (434,0xdb3ea681d00d806182e01600ad02400d0050018), (435,0xd858a842020fd074030c1800b003c81c40dc05e), (436,0x2580a00300100079036810407c020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 387 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3cc1db4ed87663a79d1ce8a74439d1ce0e4e7253891bd0cde63b31b98d8c105f82f19758b805b62d89688b3c5922bb1580aa254829894b0a4250e284933497e4b025692ac92848723e917486e3d11d88ea874a3841b10c7c63630c1670b0c51c24812008f425c02b else (if page<2 then 0x5abad4d674b31595aca9650b085822c055f8af957aabc55e0aee576abb157ea8053fa93548ea34514289942ea1450226312d095c4ada4ed26e93649aa4cd25c92748223991be8dd46ca3511a289e44a220d10487c43721b50d6869423a0c8fc67d73dd1ebcf567a6 else 0x6e2b711b78dab6cab5f1af6d746b73579aaed546a83519a7ed256923489a3ed1c67fb3b99daceb673b291940c94641b1f58e0c6b634b175886c42620b101870c2860a2ff97f6bf35f8afad7d2be85f32f957b0bd55e92ee575cbad5c72e15702b7f5bf2df56dab58)) else (if page<5 then (if page<4 then 0x8bac5c22d913388ac3f61cb0dd865c31217f0bd85d42ae1490a2850427a0ff076836c042006fe37e9bf2df82fbf7d13e65f30f967c73e2df12f807adbd69e26ef87443a19ce2e6d7333995cc0e5e72c38e9c62e2f71738adc48e1e70e384dc24e11707b7e5bdadc7 else 0xa55529a9494a0a4951ea8cb44ca05cfe27973c49dbce9272338f9c44e0e70135a9accd626af3539a74d3662d31197e4be65e12ef975cb0e4f527993c49de4ed27593a49ce4df26b93449964c926392ec96a4af23b91ac7ca3d71e08e4c6f23711b38d4c69634519c) else (if page<6 then 0xbbe5deaeef775bb7ddb6ed5768bb3dd3ee9d72db8ddc32e17704b6adb26d876beb5cd64ab17589ac3d61ab0b584ac0d58eabf55eaaed51aa87539a9a54c6a5752aa94549ea4351ca86540aa03500a7f53f69f94fba7d53e29ef4f0a7653769b94daa6cd2fa9714ac else 0x5e6ef33790))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5525 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5525 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5525 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5525 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 43, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 363) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg363 : ∀ k : Fin 2, 5775 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 5825 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (363+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 365) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5775+(i-5775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg365 : ∀ k : Fin 4, 5825 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 5898 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (365+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 369) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg369 : ∀ k : Fin 4, 5898 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 5952 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (369+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 373) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg373 : ∀ k : Fin 7, 5952 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 6001 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (373+k.val)-5952) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 380) : 5952 ≤ seedRef (i) ∧ seedRef (i) < 6001 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5952) := by
  have h := origin9Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5952 ≤ i) (hi : i < 6001) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5952) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5952+(i-5952)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-5952) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg380 : ∀ k : Fin 7, 6001 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 6044 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (380+k.val)-6001) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 387) : 6001 ≤ seedRef (i) ∧ seedRef (i) < 6044 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6001) := by
  have h := origin10Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6001 ≤ i) (hi : i < 6044) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) (i-6001) := by
  simpa only [show 6001+(i-6001)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt10 (i-6001) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6044, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs369 : i < 369
  · by_cases hs363 : i < 363
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs365 : i < 365
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs373 : i < 373
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs380 : i < 380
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
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State11]
  by_cases h : i<6044
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6044 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6044) hj
    change Sat f (wantedMask (i-6044))
    rw [q]
    exact outGood f good _ hj
