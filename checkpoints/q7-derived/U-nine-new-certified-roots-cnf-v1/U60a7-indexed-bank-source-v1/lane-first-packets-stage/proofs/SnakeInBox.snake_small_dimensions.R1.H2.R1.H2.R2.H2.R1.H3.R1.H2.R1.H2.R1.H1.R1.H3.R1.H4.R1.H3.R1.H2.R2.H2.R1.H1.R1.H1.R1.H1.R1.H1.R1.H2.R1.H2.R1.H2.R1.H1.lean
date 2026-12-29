import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x34280ae05100a404e004, 0x6f5c49005502680d4010005, 0xb401a005, 0x11401a005, 0x37ae04401680a4028005, 0x2a806402a005, 0x11402a005, 0x37ae08103e8074032005, 0xd8504601f20d9064807c032005, 0x9a02d00e603801a8090032005, 0x5200e206802a8124032005, 0x3280a404a005, 0x11404a005, 0x2a009401c409203801a80a404c005, 0x2a813408a005, 0x1b0a0688130090005, 0x29006802c0134092005, 0xfe024806401e007, 0x7c01e007, 0x11c01e007, 0x2b806402e007, 0x11c02e007, 0x5200ce06102480a4032007, 0x27812408e007, 0x2b812408e007, 0x6f5c0a00300100038018008, 0x1bd712c09200a004d014808001c008, 0x1bd7d630330190030016808001c008, 0x8c016007002000c8058028008, 0x8c02600b002000c8058028008, 0x8c02600b005700f8064028008, 0x9401a00700300148098048008, 0x4a015006801c00a4048008, 0x9402a00d003801800a404c008, 0x8c03641920c304c00e8070008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5200d005802a8134092008, 0x148070030c0d006002c0134092008, 0x70030c0d006002c013c092008, 0xc30248048014009, 0x66e8032009, 0xcdd026010c009, 0x361400b, 0x1bd712401f40c0055010007402800c, 0x7402a00d, 0xb403a00d, 0xcdd00b403c00d, 0x13405a00d, 0x5681b405a00d, 0xa200d, 0x11a00d, 0x11e00f, 0x37ae06502c014009203801800a4040012, 0x3614013, 0xdb382d010207e01c00d4048014, 0x2a8074032015, 0x1c80d4032015, 0x4c8164032015, 0x1a80cc04a015, 0x12a015, 0x4d807c03801b80c804c016, 0x1b807c032017, 0x1c80dc032017, 0x12e017, 0xcdd026010c018, 0x492018, 0x2a8073030815403a019, 0xcdd0218042019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x1c80dc052019, 0x34260b605a00e4052019, 0x1a40cf385001800b60570200082019, 0x29006802b813c092019, 0x2c8154092019, 0x2c815c092019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0x5c826412a019, 0x1a9acdd00e803c01c, 0xcdd021803c01c, 0xcdd663413801c, 0x3e01d, 0x30817409a01d, 0xd8505801f20d9064818409e01d, 0x3081740aa01d, 0x13a01d, 0x3535a3f05d027807401e, 0xcdd663413c01e, 0x30817c0ae01f, 0x6f5f3740c305002380c001f, 0x3535a130a003001740b404001f4070020, 0xb003800c205e02e01600a0020, 0xd2066343500e805c02c015a0a204400d0050022, 0x3f01f00e406a0330190074022, 0x186023, 0x1a80b4052025, 0x3280d4052025, 0x3380bc052027, 0x69033ce0ff06082fc052027, 0x19c08e027, 0xd403a01700ad054823405a028, 0x19e8054028810c028, 0x4b2028, 0x1a9a09403a81cc0e407002a00d406803000e005a029, 0xdebe6e815007102c0124070029, 0x1c00c303881a40c0029, 0x7482c4152029, 0x7482e4152029, 0x960152029, 0xd0a679c15802c, 0x4ba02c, 0x1c406202d, 0xd0a679c15c02e, 0x6202f, 0xdebe6e813008602c0140070030, 0xb803c00fa071034019c09e030, 0x2580b803c010007d03881a00a0030, 0x2040e2031, 0xcf4030c150031, 0x69034262480e004001c00c105c0280080034, 0xd20684c4900e006082f4080034, 0xda03d01780b805a8290128034, 0xda03f41f20b505682a4128034, 0x30c168034, 0xd20684c168034, 0x1b67d4d07002000ff05c0264080036, 0xd20684c16c036, 0xd4d690016c036, 0x9240b2039, 0x172039, 0x1a9a0e004001f20be050026408003a, 0xd4d07002000bc05c028008003a, 0x6a684901c008003f41c00c105c028008003a, 0x6d9c4b81c0080030c1820b805682a408003a, 0xd4d030008003a, 0xd85033809c03a, 0xdb367a01d408603501980c803a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0x17e03f, 0xd4d030010c040, 0x1b670e004001e40c105c02b413e040, 0xe004001fe0c305c02bc140040, 0x1b670e003c81ba0c105e02e0140040, 0x7002000c105f02e0140040, 0x4900fd070030417a040, 0x328154092045, 0x1bc0ce047, 0x6a68190048, 0x1c40a2049, 0x192049, 0xff078837819e0cd06182b409c04c, 0x358c22906f03701a00ca063031009c04c, 0x1ac60e603f419e0ca062027411804c, 0xe603b01a00cd065031011804c, 0x3980ec068030c15a04c, 0x6b1819804c, 0x1c40a204d, 0xe703fc1a00cf065031811c04e, 0x88439c0ee06f035c1a00cf063028812404e, 0x6b1819c04e, 0x6a682900c8034015c0aa050, 0x5c01e007103701b00d0050, 0x6d9c1e007d03881b80d0050, 0x5201f20d906182640d0050, 0x1c40c2051, 0x4081c40d2051, 0x66030c0e2051, 0x7f8360186051, 0x1a2051, 0x6c281a8054, 0x6c281ac056, 0x510218100058, 0x1b2059, 0x1ba05d, 0x1be05f, 0x1b3807203800c8060, 0x67a01c00c304481c40d2060, 0xdb367a01d40e407002180d4060, 0x6d981d40e607203800d4060, 0x70030c0e6060, 0x1bd607002e810c060, 0x4081f40e2061, 0x1d20c906182a4102061, 0xff06182e015e061, 0xff078830c15e061, 0xdc9ece41cc066, 0x1d2069, 0x18606b, 0x1de06f, 0x7883a41a2071, 0x7883b41d2071, 0x8083c41d2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x1b9307c01f80f8078, 0x6d9c1f0078, 0x1fe07f, 0x202081, 0xdc967a01d4086, 0x186087, 0x8b41a00b00500238118088, 0x7a03601aa0d0064830c128088, 0x7201d00d00648318188088, 0x7201f20d00648318188088, 0x11e089, 0x2a4132089, 0x324152089, 0x924172089, 0x970192089, 0x8841b80bc050027412808c, 0x2b413a08d, 0x33415a08d, 0x8741bc0be050027c12c08e, 0x186093, 0x19406a0270130095, 0x492098, 0xcdd6634142099, 0x5c82dc16a099, 0x10007c83d81b00d506182e016a099, 0x6082e416a099, 0x3ac0f906b830c16e099, 0x3900f106c0324186099, 0x7c8364192099, 0x6082f415a09d, 0x37417a09d, 0x7e837419a09d, 0x6082fc16e09f, 0x7f830417e09f, 0x7f837c19e09f, 0x12c07001fe0f106082e015e0a0, 0x30c1820a1, 0x1860a3, 0x9741da0a5, 0x4b20a8, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x4ba0ac, 0x7e83b419a0ad, 0x1820b1, 0x3e80fc07c03d41c80b4, 0x7e83e41ea0b5, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x1860bb, 0x8742000ff07b03b81bc0be, 0x3fc1ee0bf, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x7581fe0f906c035c19e0c3, 0x8841f80f806e03601aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x34419e0c9, 0x3b80fc06e83501a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83a41b20c9, 0x7c83c41d20c9, 0x34419e0cd, 0x7e83741aa0cd, 0x3bc0fe070037c1ac0ce, 0x7f837c1ae0cf, 0x7c83641ae0d5, 0x7f83e41ee0d7, 0xa841de0e9, 0x5420f0, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae155, 0x37ae161, 0x37ae171, 0x442195, 0x462199, 0x4521a9, 0x4421b3, 0x4421b5, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4521cf, 0x4421d5, 0x43a1d7, 0x4501d7, 0x4601d7, 0x4421dd, 0x43a1df, 0x4421f5, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x8841f20d806a830c16a099, 0x87438016008003fc1f00f106e830c1700a004f01840a003a, 0x7581fe0d806b830c13e099, 0x3980fd06e030c15a04c, 0xdeb83e41860b904c01600a003a, 0x37adb9307c030c0c2019, 0x30c0e003a, 0x4b82590e003401900c305c02a41320810300130074019, 0xcdd09702300e004c02180b0040, 0x1b670da06c8330140094035c1aa0c306002e015009904402000e406802080e8070019, 0xdb389703ac1d407003601ae0d506182e4132019, 0x12e03a018603a, 0x1f00e006181640aa019, 0x61820408203a, 0xdeb6e4c1d20c305481840b2019, 0xfe07e030c10203a, 0xdeb030c10203a, 0x7c030c10203a, 0x11083e41d80d806a83401860ad05402640d006002480e804e019, 0x25c06182e410203a, 0x25c07c830c17203a, 0x1f00e00618164092019, 0x25c07f036018603a, 0xa804b20e906182000fc06102800e805e019, 0x2a006182c01520a004402000fa0680300140074029, 0x25c124036018603a]
def ts : List Step := [⟨0xe906182000fc05502800e8060019,27,0x1e807880c80244044007980bb017402f004d804f029e01300820105020c030c07e0141028404280488149018402cc06780ef⟩, ⟨0x6182b815006803000e8070008,27,0x2dc060800c00ce0004011002100d604100778105019c04f8083007700ec0500048014102840428084811b0178024407e00cf⟩, ⟨0x3a41860a9050022010007d0300140074029,5,0x15b027801c003900c2⟩, ⟨0x3a41860ae04c82000fc06002800e8070019,37,0x158013603d0079007a00d8057c06a815e0190048805d80ba017804100828106018602440a480c20054038004781080166033c077807700ec050004801410284042807e0109⟩, ⟨0x1d20c305482000fc06102800e805e019,26,0xad007a0230032809100f201e60544067013e0280024007e01060292030803b80520136013805980cf01de05040a1010a⟩, ⟨0x9701b00c305c02b810003a,52,0x28a0510096013502060484098012d025c05200728110018e046009d80f102c202c804d8050009c0580058815d00ee01d808480ce027c05000480106029205380660119015e056402180e001be023c07e01410284042808400860166033c077815c⟩, ⟨0x12e03601920c305c02a010003a,58,0xa6009501da02c8092012c024e04980288130025c032c072811001b0038006f808f0210021805980ef02360478063807a01e2048805e00cf019002ec05d00bf02c402440618106020a041006101490162057403e013e028002400a0814201f8010c0ae00af019805640a7010a⟩, ⟨0x9701b00c305c02a010003a,64,0xc003880768116025202c80aa804d02b0026c0b180b1018a0318063807302ba01e8036802200f801ac078813d021204f80a00090029203080a700af0054011402180e001be023c0a081420214042004300b301de057008d811e024402f007e00cf019002ec06600ba017e05880ac8091018604180828104⟩, ⟨0x4b80d806182e010003a,37,0x158013603d00790118027601b00af80d502c8032005d80ba017e05880820105020c030c048814e019802bc0ac804301c0037c0ae008f01f805040a1010a021002cc06780ef⟩, ⟨0x25c07483241720a9,5,0x13b023001b00790071⟩, ⟨0xdb389703ac1d407c03801b00c305c82640b2019,7,0x2c8028814d019602c40a7810a⟩, ⟨0x25c06c030c10003a,53,0x11e0094052006000b902ce023007080e301f004d409d0134025a04b806880e5018a046009d80f102cc026c0588158029e014c06b815702ca02cc08200ef0212030c067013e028002400a08142021403f00678106012205240a7011902b2010c06f815c⟩, ⟨0x12e03e41d20c304081840b2019,10,0x9d811801e2044005f009b009c05040a1010a⟩, ⟨0x4b80d806182a00b203a,53,0xb102aa013004d8110018a03180948118012a01cc09d815e00da008803580f10208033c0778105020c0424061813e0280024004880c202b200a807000df011e03f00a0814202140420066807b029205400ab011b02a602180b4815402d0010c0ae014e⟩, ⟨0x25c06c030c0b203a,65,0x102026a029c09400790116030403980b700ca019801c008201c4045803600b1016404ec026004d0230026c07a00f302d4032005d80ba02d200ec0430104020a030c09e8109019c04f80a0009001f8041804880c2029c03300ac804301be0570066807b029205500ab009302a0033c0a08142021404880a98168⟩, ⟨0x4b80d806182a40c003a,62,0x4081430162011c0948099006c052805b8111018201b005180a7013404ec0138028004800940550118013603d00798037019c04f80a000900184053805780df00540114021815c019e023c07e01410284042803d814902a8055808f815302d005ac06400bb0198056405d0091018604180828104⟩, ⟨0x25c06c030c0c003a,61,0xb20150045005880fd01c404a007d00fb0102020c04200470090029c03700280136044008b8118027601ac078816c017404100778105020c030c09e8109027c05000480091029203080a700af02b2037c015004302b8023c07e00cd02a805580498150019e05040a1010a023e054c0b4016b⟩, ⟨0x25c06c030c15003a,52,0x1c802c809a80a8025002c404400e201f403ec0408084008e0120037009b0220046009d806b01e203bc09e8109027c050004801490184053805781590086038006f815c011e03f008400cd02a805580498150019e05040a1010a023e054c0b4016b⟩, ⟨0x2a814807f83e41b00c806182e014007c03401840b005502000e8052019,48,0x12c04b0074009f026e04d802b01140222040802200a700c6023800c00170164028c00000990150009800580ff02000404083010702100190061813e028002400a480cc0126033c0128024013602bc015008f01f805040a1010a⟩, ⟨0x4d825011808003fc1f20d806a830c1820bf05c02640d005801d00c0052019,27,0xf0010001d007c00fc024808200b8021407100eb01f403f80340092027e04f4084809000540114067808f01f805040a1010a⟩, ⟨0xeb03fc1f20d8061812408e007,7,0x40805380b2003000640a1010a⟩, ⟨0x12e036018603a,69,0x6900c60038005000d000005c401b0047010404d40a18128025202200b800b102de01b009d8024004a046004d80f401e605b805e816d02d6048008f811d0238046808d809302ac05500a9815000f603340b400e0008a00a806f804302b802bc0660159019e042003200c3027a042401b808f012005040a1010a01f80524061014e⟩, ⟨0x97018603a,24,0x138026c055814b021e047c08d015402a6054005980b402e403080a700cf01de023c07e0141028404280488149⟩, ⟨0x3fc1b20c30340124074005,57,0x132025002940888097014e03e802580840164010001a8115003c006805180b1000e0010008800b0200040409e81090120033408d00ee012605400120029005800dc0a3807800ea01d00b98045008402ac04e014902a8047c0a980b3016803bc067808f01f805040a1010a⟩, ⟨0x1fe0d9064030c0d003a,65,0xa6018804cc054812a0252027803e8114022200c8018803a014e007000d00b2003c006000a0019002c00000ba00dd020004f40848090012203d4066811a024403b80498150004a00a4016003701be051c03c007500e805cc02280420156027004d814902a8047c0a980b3016803bc067808f01f805040a1010a⟩, ⟨0x7f030c130058024811c074007,46,0x500056006200d001700a70034007800c0012002c03fc080810800ea01d00b9811a005200b001b80450084023c07e0131025202280a900df019a03b80498150028e055004e014902a602cc06780ef012205040a1010a⟩, ⟨0xd9064030c0d003a,43,0x4480a300a301620044005800002ec04c4094808a02a405d40a3804201be02ac012809c0052026c01b802c011e03f0048814901ea05cc0668154023e054c077009302a002cc05a00ef019e05040a1010a⟩, ⟨0x3f81b20c30340140074005,81,0xf0014401fc07c800f01020014023006b01ac034c085811301b803a804200de006a0100020805b0034007802e80550006001800480ff0200042009e8109027c050004800f500ea01d00b9814902360438058810d008a010804c0123024e04c4094812f025404e4094008a02a4037c06680ee0126054004380230234054c01580e602a802cc05a00ef019e023c07e0177012205040a1010a⟩, ⟨0x1fc0d906181a00a003a,59,0x28c00d80e900d603c400980d901b4020002a0056010200e401d003d003c00540000178024e04a4045009802a4042009f01400120024407a8173019a03b8049815001be02c808700b1021a01140210087004604680a9802b01cc055005980b401de033c04780fc028205080850177⟩, ⟨0x12403f01a80c906181600ae05001d00e4032015,47,0x18402f005f01a8034c08600b5025e04e006c80da025404a402a005600fa01f801c803a007a03fc0800108027a0424048009101ea05cc06681540242054c077009302a002cc07780b1008a033c04780fc028205080850087⟩, ⟨0xd906181a00a003a,63,0x32405d80ba00b2023407600dc025000d404b801a01d60020000003000ba015400a8041003e00780bd011902f204100828106020e0420061809100ea01d00b98149019a0484077009302a0043406f80b2021c01140210087004604680a9802b01cc055005980b401de033c04780fc028205080850177⟩, ⟨0xe806803241860b8040818007401c,25,0x12f01a404a806a008900be039c02a005601fe0400084008f01f803d40b980cd02a603b80498150019e05040a1010a⟩, ⟨0x6c830c0d003a,58,0x9880a1025203d804a00c900ba00b401c805702f8036c05d80ba015c029005600b0006605ec04380450162008c015804201be043c08680e602ee041007f8101020a041808381080186023c07e0091029203d40b980cd02a8024c0a801410284042808d0153016602d006780ef⟩, ⟨0x12407041b20c305c02380c005502400e8010005,36,0x4004003100d000d401ac05c006f0210019009f0140012003f0048814900e803d40b9815301ee03b80498150016602d007780cf0282050808500c202fa04ac092812a⟩, ⟨0x1c106c83241860b801d00e403a019,55,0x168030817e016c03700750000010800540200041003c00e405880b201be043408700e6013a04f408480900122055008d012101dc024c0a8005d00ae042001a801a005e01d403a01730054054c022808f01f805040a1010a015a05f405980b4019e03bc0a48128⟩, ⟨0x8743980f706c830c0c203a01c8074032017,46,0xa30058016a018405b015201b803ec07500840080010409e81090120024407a8154024203b8049815000ba015c0840035003400bc03a807402e600a80a98045011e03f00a08142021402b40be80b30168033c0778149⟩]
def os : List (Nat × Nat) := [(349,0xe906182000fc05502800e8060019), (350,0x6182b815006803000e8070008), (351,0x3a41860a9050022010007d0300140074029), (352,0x3a41860ae04c82000fc06002800e8070019), (353,0x1d20c305482000fc06102800e805e019), (354,0x9701b00c305c02b810003a), (355,0x12e03601920c305c02a010003a), (356,0x9701b00c305c02a010003a), (357,0x4b80d806182e010003a), (358,0x25c07483241720a9), (359,0xdb389703ac1d407c03801b00c305c82640b2019), (360,0x25c06c030c10003a), (361,0x12e03e41d20c304081840b2019), (362,0x4b80d806182a00b203a), (363,0x25c06c030c0b203a), (364,0x4b80d806182a40c003a), (365,0x25c06c030c0c003a), (366,0x25c06c030c15003a), (367,0x2a814807f83e41b00c806182e014007c03401840b005502000e8052019), (368,0x4d825011808003fc1f20d806a830c1820bf05c02640d005801d00c0052019), (369,0xeb03fc1f20d8061812408e007), (370,0x12e036018603a), (371,0x97018603a), (372,0x3fc1b20c30340124074005), (373,0x1fe0d9064030c0d003a), (374,0x7f030c130058024811c074007), (375,0xd9064030c0d003a), (376,0x3f81b20c30340140074005), (377,0x1fc0d906181a00a003a), (378,0x12403f01a80c906181600ae05001d00e4032015), (379,0xd906181a00a003a), (380,0xe806803241860b8040818007401c), (381,0x6c830c0d003a), (382,0x12407041b20c305c02380c005502400e8010005), (383,0x1c106c83241860b801d00e403a019), (384,0x8743980f706c830c0c203a01c8074032017)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 349 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x28593c89d64d0264130897c49e23f91c08da4032010fcc7e23e61f10f807483941b48d3468832f1948c9863831517f0bac5c42d81528a8854029a14c89e04aa25411c88dc46222a11388903701b50d4051427213208203601a80cf05c82c014c09204881a8048010 else (if page<2 then 0x5f52f11780ba75d1ae5571cb855afad6953aa9254628d1462a30500a6892c895948823751988be45621e90e884040e2004f747a23b39d8ce827393979c8ce4271b3799bc0dae6d33641ac8d606af3569a78d3a69c34c9a58c7463131698acc3c5f72f61608a58510 else 0x930c94e4791c68e0c6c635d1ab8d4466e3231838b2c54a26f115889c4261fd0f386b43361950bf84c42120f902080a3fd5facfd27ca3e41efcf4779ebc89de0e7e7313981cb0e4d716b815ab6d596ac34b1a3cd0267f33f59f8cf5676b3858e2c6e631309984abef)) else (if page<4 then 0xc8ce3ff1ef8dcc53e28712787ec37614307d82ec13e09aff17cebc7dd52e6f732b965c9ee2770fb845b9edbd6d5b685b3ed976b3b4fd8aec155cfadf56c2b33580abd55deae556aaad5566a71520a7fd20e87b438a0ed0067c53e19ee4f6a7ab322985cbca589262 else (if page<5 then 0xe16f0b3857c12e086fcf79dbc9de16f0377bbb8dd76eaf74db9edce6e6b733b8cdc5ee2b711b87db6ed9f6a3b41d98ec535f7adbd5e6aa7521a89d346957485a2ed0d67733959b0cd4e68733598ccc2e60f30397bcbd64c325d92dc9664af255929c92648b24191a else 0x1daaed0f677b39d99ecc765fb25d8dec4761bae3d62ea9753ba61d2ee8773eb9edce8e6cf2678d5c69e2370cf863c2e))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 3, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 323) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg323 : ∀ k : Fin 3, 7234 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 7282 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (323+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 326) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg326 : ∀ k : Fin 1, 7282 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 7327 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (326+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 327) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg327 : ∀ k : Fin 2, 7367 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 7409 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (327+k.val)-7367) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 329) : 7367 ≤ seedRef (i) ∧ seedRef (i) < 7409 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-7367) := by
  have h := origin4Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7367 ≤ i) (hi : i < 7409) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-7367) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 7367+(i-7367)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-7367) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg329 : ∀ k : Fin 3, 7409 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 7457 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (329+k.val)-7409) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 332) : 7409 ≤ seedRef (i) ∧ seedRef (i) < 7457 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-7409) := by
  have h := origin5Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 7409 ≤ i) (hi : i < 7457) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-7409) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 7409+(i-7409)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-7409) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg332 : ∀ k : Fin 2, 7457 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 7498 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (332+k.val)-7457) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 334) : 7457 ≤ seedRef (i) ∧ seedRef (i) < 7498 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7457) := by
  have h := origin6Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7457 ≤ i) (hi : i < 7498) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7457) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 7457+(i-7457)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7457) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg334 : ∀ k : Fin 4, 7498 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 7548 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (334+k.val)-7498) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 338) : 7498 ≤ seedRef (i) ∧ seedRef (i) < 7548 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-7498) := by
  have h := origin7Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7498 ≤ i) (hi : i < 7548) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-7498) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 7498+(i-7498)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-7498) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg338 : ∀ k : Fin 11, 7548 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 7595 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (338+k.val)-7548) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 349) : 7548 ≤ seedRef (i) ∧ seedRef (i) < 7595 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-7548) := by
  have h := origin8Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7548 ≤ i) (hi : i < 7595) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (i-7548) := by
  simpa only [show 7548+(i-7548)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt8 (i-7548) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7595, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs329 : i < 329
  · by_cases hs326 : i < 326
    · by_cases hs323 : i < 323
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
    · by_cases hs327 : i < 327
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs334 : i < 334
    · by_cases hs332 : i < 332
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs338 : i < 338
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 36 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 36, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<36) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<36) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9]
  by_cases h : i<7595
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7595 < 36 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7595) hj
    change Sat f (wantedMask (i-7595))
    rw [q]
    exact outGood f good _ hj
