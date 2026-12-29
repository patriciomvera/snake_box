import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x1bd7cc7013c09a0300100074010004, 0x358da14cf387301fa0ca062027401a005, 0x9a02d00e603801a8090032005, 0x6f5c09a04901a80a4032005, 0x1a80a404a005, 0x9401a007003501800a404c005, 0x2a812408a005, 0x2900680308154092005, 0x11c02e007, 0x37ae08103f807c032007, 0x27812408e007, 0x33812408e007, 0x6f5c0a00300100038018008, 0x8c016007002000c8058028008, 0x9402a00d003801800a404c008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5200d005802a8134092008, 0x148070030c0d006002c0134092008, 0xd4d05200e206802b8154092008, 0x66e8032009, 0x66e8052009, 0x11e00f, 0x37ae06502c014009203801800a4040012, 0x3614013, 0x1a8074032015, 0x2a80d4032015, 0x1b670e004001860c105c0100074018, 0xcdd09703300e006c02e014009d0440218080018, 0xcdd026010c018, 0xcc03601700a004c8250110018, 0x19bacc686601ae0d505c0264110018, 0x7c83541860b50548280132018, 0x492018, 0x337425c124046010c06002b8124040019, 0xcdd0218042019, 0x9402a00d006501a80c0052019, 0x1c80d4052019, 0x1c80dc052019, 0x25c1240380072019, 0x2c8154092019, 0x2c815c092019, 0x308164092019, 0x3c8164092019, 0x3c81640ae019, 0x3c81840b2019, 0x5c826412a019, 0x920132019, 0xcdd663413801c, 0x28008002080f806a01d, 0x1ac60e603f41e20ca06201840ba01d, 0x3535a3f05d027807401e, 0x25c12405001c00c0040010405a020, 0xb0038010006102f01540a0020, 0xb0038010006102f01700a0020, 0x1a9a0a002e81720a904c8218100020, 0x1a9acdd0184074021, 0x3f01f00e406a0330190074022, 0x186023, 0xcdd05200d00670268124052027, 0x19c08e027, 0x19e8054028810c028, 0x4b2028, 0x1a9a09403a81cc0e407002a00d406803000e005a029, 0x1b670b803c01cc0e407002000e4068030014005a029, 0x6d982e00f007503981c0080038819405a029, 0x15005c0100071033814005e029, 0xdebe6e813008602c00d4060029, 0xdebe6e815007102c0124070029, 0xb802a410007d03881940a0029, 0x7482a4112029, 0x7482a414a029, 0x7482a414e029, 0x7482c4152029, 0x7482e4152029, 0xd0a679c3580bc055029011802c, 0x22107f83b01600ae056829011802c, 0xd0a679c15802c, 0x30c15006002480e807002d, 0x3e810407a02d, 0x3e81c40da02d, 0xd0a679c15c02e, 0x3881bc09e02f, 0xdebe6e813008602c0140070030, 0x361598d0b8034419a08003881a00ce030, 0xa800e2031, 0xcf4030c150031, 0xda03d01780b805a82c8148034, 0x30c168034, 0xd20684c168034, 0x4ca034, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0x49214004001fc082037, 0x9240b2039, 0x1a9a0e004001fa0a904e826408003a, 0xd4d07002000bc05c028008003a, 0x6a684901c008003f41c00c105c028008003a, 0xd4d030008003a, 0xd8507381dc0de065031809c03a, 0xd85033809c03a, 0xdb367a01d408603501980c803a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0x86010007d03a01b00b803c, 0x1b670e003f01e40c105c027c0f0040, 0xd4d030010c040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x4b82480700304172040, 0x26412e09201c0040, 0x924182041, 0x328154092045, 0x6a68190048, 0x1c40a2049, 0x3081640aa049, 0x3081640ae049, 0x2000ff07c830c1700b504c81840b2049, 0x2c4152049, 0x3b01a00cd06503101600a0047023011004c, 0x1ac60e603f419e0ca062027411804c, 0xe603b01a00cd065031011804c, 0x3980ec068030c15a04c, 0x6b183980ec06e032818804c, 0x6b1819804c, 0x5c01e008003e81c40d004d, 0x7381ae0d0067830c13e04e, 0x39c0ff066830c15e04e, 0x6b1819c04e, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0x36ce0f004001b80d0050, 0x1c40c2051, 0x7f8360186051, 0x1a2051, 0x6c281a8054, 0x3c81840b2055, 0x19ba0cc03201860b804f82200b2055, 0x35340c806182600b2055, 0x6c281ac056, 0x30817c0b2057, 0x3c81840b2057, 0x510218100058, 0x1ba05d, 0x7c03601920c304401fc0c205f, 0x1be05f, 0x1b3807203800c8060, 0xdb367a01d40e407002180d4060, 0x6d981d40e607203800d4060, 0x70030c0e6060, 0x1bd607002e810c060, 0x6f5c1c00c3050027811c060, 0xdeb0380186060, 0x4b217003e81c40ca061, 0x4081f40e2061, 0x4081fc0e2061, 0xf806182040e2061, 0x1b9307c02040e2061, 0x37260fe07e02040e2061, 0x1bd6dc982040e2061, 0x19ba07f837c1aa0cf0618264100061, 0x1d20c906182a4102061, 0xff06182e015e061, 0x6b1b4299e704681c40da065, 0xdc9ece41cc066, 0x1d2069, 0x18606b, 0x1da06d, 0x1de06f, 0x7883a41a2071, 0x7883b41d2071, 0x8083c41d2071, 0xa801e2071, 0xdb381f80f8072, 0xde06d9c1e4072, 0x1ea075, 0x1b9307c01f80f8078, 0x36ca0fe07e03e01e4078, 0x6d9c1f0078, 0xde06e4c1f0078, 0xdeb6e4c0fc07c, 0x1fa07d, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x22107a03601aa0a204a0248114086, 0xdc967a01d4086, 0x186087, 0x2a4132089, 0x970192089, 0x18608b, 0x33413a08d, 0x37413a08d, 0x33415a08d, 0x33c15e08f, 0x186093, 0x3a80fd06c0354186094, 0x7501e80d806a8348188094, 0x6a8274132095, 0x6a82d4132095, 0x7581bc0d806b834818c096, 0x6b827c132097, 0x492098, 0x7501b80d806a830c13a099, 0xcdd6634142099, 0x7c82e416a099, 0x3ac0f906b830c16e099, 0x7c8304172099, 0x25c1240380172099, 0x3900f106c0324186099, 0xcdd663413c09c, 0x13e09d, 0x10007c83d81ae0d506182e016a09d, 0x37417a09d, 0x7e83741aa09d, 0x6082fc16e09f, 0x7581b00d7069031817e09f, 0x6f835c19e09f, 0x30c1820a1, 0x1860a3, 0x1a407202b01500a5, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x7c83a41720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x6a815c0ab, 0x6c816c0b3, 0x4ca0b4, 0x7e830417a0b5, 0x7c83d41aa0b5, 0x7e83e41ea0b5, 0x7f03f01ee0ea07303581740b6, 0x19bacc6892438010007e83041700b7, 0x7c83dc1ae0b7, 0x4921c008003041780b8, 0x7e02000f907b03d01b00b8, 0x43a0fe07e03c81d40ba, 0x1860bb, 0x26412e09201c00c0, 0x18a0c3, 0x18e0c3, 0x73c1f00f006c03401920c3, 0x1960c3, 0x7581fe0f906c035c19e0c3, 0x1a60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x7501e80dc06c03541a40c4, 0x7c83c41d20c9, 0x7e83741aa0cd, 0x7e83e41ea0d5, 0x7f83e41ee0d7, 0x3f41ea0dd, 0x3f41ea0ed, 0x5420f0, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae135, 0x432141, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae171, 0x438199, 0x440199, 0x444199, 0x45a199, 0x462199, 0x4421a5, 0x4521a5, 0x4421ab, 0x4421ad, 0x43a1b3, 0x4421b3, 0x4421b5, 0x4381c1, 0x4401c1, 0x4461c1, 0x4581c1, 0x4621c1, 0x4401c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x43a1cf, 0x4401cf, 0x4601cf, 0x4421d5, 0x4501d5, 0x45a1d5, 0x43a1d7, 0x4401d7, 0x45a1d7, 0x4521e9, 0x43a1f7, 0x4381f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x4ca249, 0xa804b8258, 0x353598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x37adb67, 0x37adbc1, 0x8841f20d806a830c16a099, 0x7581fe0d806b830c13e099, 0x3ac10107f83601ae0c3, 0x37ae22808003f41b00c305c018408003a, 0x37ae1cc0e004001fa0c305c018408003a, 0x7002000fd06182e015a040, 0x382160078830c15a06102c015c0aa03a, 0x37adb9307c030c0c2019, 0x30c0e003a, 0x1b67d2004a01860c105f82f413e06801680a4032008, 0x1b6704081e40e4071, 0x37af9ba12e030c13006002c0140060029, 0x1b670da06c8330140094035c1aa0c306002e015009904402000e406802080e8070019, 0x4420fd06c03541860bd, 0x3ac1c007f83601ae0c306082f01700a0, 0x12e03a018603a, 0x1f00e006181640aa019, 0x7f03c01b00d5061828013a08804001a00c003a, 0x61820408203a, 0x30c18006001d00d4052019, 0x12e09201fc0d806182e013a03a, 0x6f5c1d80c3060829810006f030817808203f01d00c003a008, 0xdeb6e4c1d20c305481840b2019, 0xf007483601920c305481fc0de03a, 0x150030c1600a004402000fe0680300140074029, 0x12e09201fc0d806182e010003a, 0x33742480fb06601fc0f706c030c1700b5050027c132088, 0x12e09201fc0d806182e00c003a]
def ts : List Step := [⟨0x9704900fe06c030c17003a,50,0x158044003c0588079013a023204e009301250244018c07680740146029005080a602c603a802d80df00e201b40ad00bd02c2035c0ae004701c600fc02b013b0278040003400bf0282050c0348144028a040807a00c001fc01a80a80157⟩, ⟨0x43a10007f03e41e80d806183041700b505202640d004902000e8068019,39,0x27405201130028024004980f0005203a4079008c00b004e80a40121024c048c03700eb01e6047c07000ff017e05040a18069018003f80350150002a034403400f4028805140810100⟩, ⟨0x12487582000fe07c83d01b00c306082e016a0a404f81a009203a,26,0x7700dc01ba03ac079006f00c404e4091016500e403dc07d80fd01fc008806880cf00d003d00a201450204040002e013d⟩, ⟨0x12488b42000fe07c83d01b00c806182e016a0a404f82200d003a,22,0x6500cc01180238049815a00c8059806000f601c003ec03400f4019e01d00a20145020404cc09b0119⟩, ⟨0x30c18004901d00d4052019,10,0x49802b02b4056c03200c001c005100a28102⟩, ⟨0xa804920fe06182c01100800340124074029,26,0x5d80b302c0026804c802b012603f006000e001fa03f807f80ab00d4008806880cf00d003d00a201450204040003a8150⟩, ⟨0x11683f81e80d8064030c17009f04c82200b203a01a80c0052019,42,0x800400cc01fc06f0106019a033808601040120026404d808c005400ac04700fc01ec03dc07d80fd01fc03fc055813f00d4005401200c000e800c406c010000d003d00a20145020404cc09b0119⟩, ⟨0x30c0d006002c012407403501800a4032014,33,0x6007a00000548009012e0044007001802260438087809b01f803f400c80bf0282050c03480fe00d4005401200c000d003d00a20145020401d40a80026⟩, ⟨0x22d07f03d01b00c806182e016809f04c822010206801d00c0052019,46,0x1e803a000c000c002800000120044007001802260440087010f013e0280052016b02d40068013005a007602ac0a00101003202fc0a0814300d203f800a8024018001d403a015000620360080006801e805100a28102⟩, ⟨0x24911683f81f20f406c03201860b8052027c11008103400e8060029,5,0x16702d8008806780bd⟩, ⟨0xfe07e030c10203a,18,0x4c00a3021803f007f80ab017e05040a180690288051408100f4018003f80350150⟩, ⟨0x12488b41fc0f906c03201860b8052027c11008103400e8060029,35,0x290089816b0024006c014807e00b40230085010901da041c0b6812d01ec03e40a00101017e05040a18069018003f80a80015004401a007a007402880514081016e⟩, ⟨0xdeb030c10203a,14,0x4e80a4017e05040a180690288051408100f4018003f80350150⟩, ⟨0xdb389241fc0f906c03201860b8052027c11008103400e8060029,27,0x1380a8814d00de0188092816f0202050c034801500440344067806801e8040005e806d02b403000a20145020405b80878170⟩, ⟨0x9241fc0f906c03201860b8054829010206803000e8060029,48,0x404ac00680000246005c0050061013800d006b81710164026804c80fc01ec03e407e80fe015605080a00101028601a403500150048008806000d100d003d008000c1019e01d403a0144028a04080a800bd02b402e80b70170⟩, ⟨0x7501fa0f906c035418609d,5,0x104020e036c07b00fb⟩, ⟨0x12e03f81f20d806182e015203a,53,0x7b01060310005807f00000048004008c02e6035c0b78131024a048c0a60011025800ac0a58172022605c00b7015a017a05a4024003f027c015803c8075021601d007380e601ec03e408001500154055c00a802200d003d00a20145020403040678164⟩, ⟨0x7c030c10203a,20,0x2a402dc04d0099014403f007e80ab017e05040a180690288051408100f4018003f80350150⟩, ⟨0x24907f03e01d20d806182a40c003a,45,0x81010603e0042008b010e035c0af815901ca01d004800bb005800b405980b7022a026804c809b01f803f407f00ff0156054005500d100d003d00a2014502000304067808c02b0024c0ba80c001c000880350102⟩, ⟨0x9701fc0d806182e015203a,31,0x21c0af80e50176045403a00b8029e00ac017008902ec024c0ba817401c002fc0a0814300d205100a2810201e8030007f01500154055c0110164⟩, ⟨0x25c07f03e01b00c305c02000c203a,50,0x18803301a004ac0988094024e00dc06b0095018402ec08a0074016c02e00a7802b005c022407b00f901fe040008180bf0282050c03480fe02a0033c012006801e805100a2810b027c038c0bb808c02b0024c06000e0004405900350102⟩, ⟨0x12e03f81f00d806182e010003a,54,0xaa00f100c40468093015502420480094812701ac030803a0090005800b405b810c0224043c04d0099013605e0046015801f803f407f00ff015601a8055002201a2033c03400f40288051408101000160042c09f00e302ee055c0a80060012603000700164⟩, ⟨0x11083e41d80d806a83401860ad05402640d006002480e804e019,30,0x4b80a9004a00f002d007d029004ac07e00fd0280040403400bf01fc00f807000570282050c0348144028a04080878113013601a807a00c0⟩, ⟨0x9701fc0d806182e010003a,61,0x5e00be034c0a68135024605e805d800f01660430089010f009c0240046009a0132026c027802a005200ac03a010502f2018004980fc01fa03f807f8101015601a805500cf002a00880b20068007c030007000570282050c0348144028a040807a00b0015e02b8085813e01c605dc0ab8150⟩, ⟨0x24909404001fa0f907603601a00c305c02a00d006002c812408003a,30,0x91817a029a01380460040001e00a403000fc01fa03f808080ab00d4033c00a802200d000f806000e000ae05040a180690288051408100f4⟩, ⟨0x1bd712484001fc0fd07c83b01b00d006182e0150068030012408003a,39,0x38403e81650256046c091012301da03bc02c805d004c009c022801302f803f00800140020201a80a800cf002a0088034003e01c005040a1806901e801b40600144028a04080878113⟩, ⟨0x4b80fe06c030c17003a,58,0x48014e01c2034c04601650268052007681220246016402e814c004c009c096011c008a052c015817d00e8041408a006d02ea05c00b7015a02f602b805780b0021604f801f00e302ee033c011016401f803000700140020201a00a0814300d205100a2810201e805400550157⟩, ⟨0x25c06182e410203a,11,0x33c03800d400da05d40ad00c002880514081006a⟩, ⟨0x25c07c830c17203a,26,0x2d016800e8034806a0105019e0088085813b027c00f807180e4018003800a001010282050c0348144028a040807a0157⟩, ⟨0x1f00e00618164092019,8,0x13202dc015802c01f803f407f00ab⟩, ⟨0x9701fc0d806182640c003a,33,0xd60250042c099013e0192038c0860176013203f007e80fe01fe02ac0ab802f0118056003a0181004403540c0009302fe05f806000e000d405100a28102⟩, ⟨0x4b80fe06c030c13203a,42,0x7100d6026e04a009900380192044805b014f005c060803a01810118056001780240044035407e00fd01fe040c03400bf0282050c0348144028a040807a00fe00d4055c049817f018003800c0017e⟩, ⟨0x25c07f036018603a,8,0x96038c01f813b019e060c0bf0157⟩, ⟨0xa804b20e906182000fc06102800e805e019,27,0x27803380b7016a010c073011500e80578015802e0126038005580bf0282050c0348144028a040807a00c001fc054001f80e3⟩, ⟨0x54025907f83a41860980308140074038,24,0x5601d002a00a602e0061402900a70202050c03480bc00ac054002580e3007e007803400f40288051408100c0⟩, ⟨0x9704900d8061826010203a,54,0x36012601ae04e806c80f2021003b0048008c0046023c03a00ea01cc01c4036815202ea056805e80ff0200043402580e30048026405580fe01fa03f004d015300ac054001f810e01360618014001e00d005100a28102027604f0045018402ae01a807a00c0⟩, ⟨0x4b824806c030c13003a,58,0x9700820254014803e00550086021406300a900fe025c056004e010001180430041030e02c808a809a0132026c0c30028003c03f007b00f901fa040408000ab00d002fc0a0814300d205100a2810201e8030007f006a0154055c05e008a030802c402b013c02a000fc071813b⟩, ⟨0x2a006182c01520a004402000fa0680300140074029,42,0x638052010601e802a8043010a0318054807f012e02b00270080008c021802080f601f2040408000bf0282050c0348144028a0408058805602a0026405580fe01fa03f004d0115013601a807a00c0⟩, ⟨0x4b824806c030c0c003a,55,0x52404800d700280074046011902680084092812200e803a800e00e600e201b40ba815a017a062405901130134026404d80fc018003f407f00ab00d4054005500bc0114061009e0016008e012802580e302ae00fc09d80d100d003d00a20145020404000180188⟩, ⟨0x4b824806c030c10203a,55,0x4d009100fa0038020c033800b001802400000014000e01cc04600100022008403c00ea00e8044c038806d014c05d40b8015a017a030007f00ab0282050c034806a02a002a80450184002c012c0718157007e04ec068806801e805100a28102020000c00c4018a⟩, ⟨0x2c00ff06f833c18609904001840a003a,11,0x23001b00a5012c01a801c806801e805100a28102⟩, ⟨0x6d9f5340e905481840b2055,5,0xe600e802dc03b008d⟩, ⟨0x36ce25c124036018603a,67,0x57401900f500e20244018805a01d4024006580cc004002300c6801f023404c0032818c0158020c0430053015a045408a01120110051807b80f9028001a8055008a0162015809e0150002c011c02480d100d00400018018800a4029c0c501840096038c0ab803f0276050c0348144028a040807a01010126062c06000e0⟩, ⟨0x6f5f6cc2a007f830c1600ae05202641000680308140074029,35,0x4bc0268065009c063005400420106019c0560053015a010c0430087022a045006000f701f203f407f00ab028201a8058815000a4050c0348144028a040807a0101⟩, ⟨0xde06e4f5340e905481840b2057,5,0xe6017001d00490077⟩, ⟨0x4b824806c035418603a,73,0x6b0222014402800350098055803100b401b4025005f00c501a0032c06b8149029403a00920134023c04740988118022c045c01000c3019004040350150008e03440800030007201a005c80bc012006400a3818f031c029c02581880094012001f813c011406100550093031603800c500e30276055c05f8141028601a407a00c001fc05100a28102⟩, ⟨0x25c124036018603a,37,0xe600e802e003b008d011806440a3818f031c024c0c580a703140620025804a0090038c01f813b0278038005f8141028601a40a20145020403d006000fe0154055c0450184⟩]
def os : List (Nat × Nat) := [(356,0x9704900fe06c030c17003a), (357,0x43a10007f03e41e80d806183041700b505202640d004902000e8068019), (358,0x12487582000fe07c83d01b00c306082e016a0a404f81a009203a), (359,0x12488b42000fe07c83d01b00c806182e016a0a404f82200d003a), (360,0x30c18004901d00d4052019), (361,0xa804920fe06182c01100800340124074029), (362,0x11683f81e80d8064030c17009f04c82200b203a01a80c0052019), (363,0x30c0d006002c012407403501800a4032014), (364,0x22d07f03d01b00c806182e016809f04c822010206801d00c0052019), (365,0x24911683f81f20f406c03201860b8052027c11008103400e8060029), (366,0xfe07e030c10203a), (367,0x12488b41fc0f906c03201860b8052027c11008103400e8060029), (368,0xdeb030c10203a), (369,0xdb389241fc0f906c03201860b8052027c11008103400e8060029), (370,0x9241fc0f906c03201860b8054829010206803000e8060029), (371,0x7501fa0f906c035418609d), (372,0x12e03f81f20d806182e015203a), (373,0x7c030c10203a), (374,0x24907f03e01d20d806182a40c003a), (375,0x9701fc0d806182e015203a), (376,0x25c07f03e01b00c305c02000c203a), (377,0x12e03f81f00d806182e010003a), (378,0x11083e41d80d806a83401860ad05402640d006002480e804e019), (379,0x9701fc0d806182e010003a), (380,0x24909404001fa0f907603601a00c305c02a00d006002c812408003a), (381,0x1bd712484001fc0fd07c83b01b00d006182e0150068030012408003a), (382,0x4b80fe06c030c17003a), (383,0x25c06182e410203a), (384,0x25c07c830c17203a), (385,0x1f00e00618164092019), (386,0x9701fc0d806182640c003a), (387,0x4b80fe06c030c13203a), (388,0x25c07f036018603a), (389,0xa804b20e906182000fc06102800e805e019), (390,0x54025907f83a41860980308140074038), (391,0x9704900d8061826010203a), (392,0x4b824806c030c13003a), (393,0x2a006182c01520a004402000fa0680300140074029), (394,0x4b824806c030c0c003a), (395,0x4b824806c030c10203a), (396,0x2c00ff06f833c18609904001840a003a), (397,0x6d9f5340e905481840b2055), (398,0x36ce25c124036018603a), (399,0x6f5f6cc2a007f830c1600ae05202641000680308140074029), (400,0xde06e4f5340e905481840b2057), (401,0x4b824806c035418603a), (402,0x25c124036018603a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 356 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x4aca4411988b54202070fb47cd3e01ee0efa7393941c1cde06d13641ac8d606a034f1a74d3867e31898b4c5861e30a17b0bc45ca2dd1608aba55226192f48fe4702368d5869a3341948c986383151758a804f025612a08e046e1c00d2850025e0e806c025c028010 else (if page<2 then 0x80a402dfeafd67e93f05ef8f587a9bd3de8ef3d7783b4dd02e7a7313985c5ae286f0356dab2d586963479a3ad0267eb3f19e6ce1640b1c58dcc5e615309984ac1c5d3ae9572eb855b7ad695ecac1555aa314dea6d518a8c145ca2b51427e93449804bf25d92e4964 else 0xa41d12287b438a1bd0ca85d41ea0ed0628033fa9f2cf867c13dc9ed4f56645319985cbca5892ab930c94e49f247922c91248723e91e48ca4451d58e347063631ae8d4466e3271918b2c5562a71528a1450627d13788ac44e1e70d0867433214b09d84c423e10f030)) else (if page<4 then 0xc9664af255929c91e48b24191cc8d64672098dcc6962fb1518a3c4d625312788ec4661ff0eb835c17609f04d814bfc5fdef6378fbaa5cc2e5b727b8adc3ee156fdb795b7adb56d8b6adb46d676a4b4fd9c2cc5633b185862c2d60aaf8d6fab695b2aca5602ae54ff else (if page<5 then 0xe13704381dc0be05700f7fdbf8deeef0777dbbddddeeeb771bb0dd66eaf753ba8dd36e9773db9cdcd6e33717b89dc46e1f6dbb67db36d6f6abb45da1ed07681b3ed9eecf3629afbd5e6aa7551a89d346957485a34d1768ab3db9dcce9e687319935c98e4c325d92d else 0xebdf5ebaf3d78ebaf5c7ad1d64eb1f58baafd52ea7752fa8dd2ee8073ff9f3cf6e7472e394dc97e4b71e78d5c46e20f103867c31e1770b7859c2b))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 8, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 328) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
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
theorem origin1Pg328 : ∀ k : Fin 2, 7234 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 7282 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (328+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 330) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg330 : ∀ k : Fin 3, 7282 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 7327 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (330+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 333) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg333 : ∀ k : Fin 2, 7327 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 7367 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (333+k.val)-7327) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 335) : 7327 ≤ seedRef (i) ∧ seedRef (i) < 7367 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-7327) := by
  have h := origin3Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7327 ≤ i) (hi : i < 7367) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-7327) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 7327+(i-7327)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-7327) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg335 : ∀ k : Fin 1, 7367 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 7409 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (335+k.val)-7367) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 336) : 7367 ≤ seedRef (i) ∧ seedRef (i) < 7409 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-7367) := by
  have h := origin4Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7367 ≤ i) (hi : i < 7409) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-7367) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 7367+(i-7367)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-7367) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg336 : ∀ k : Fin 4, 7409 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 7457 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (336+k.val)-7409) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 340) : 7409 ≤ seedRef (i) ∧ seedRef (i) < 7457 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-7409) := by
  have h := origin5Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 7409 ≤ i) (hi : i < 7457) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-7409) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 7409+(i-7409)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-7409) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg340 : ∀ k : Fin 2, 7457 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 7498 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (340+k.val)-7457) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 342) : 7457 ≤ seedRef (i) ∧ seedRef (i) < 7498 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7457) := by
  have h := origin6Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7457 ≤ i) (hi : i < 7498) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7457) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 7457+(i-7457)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7457) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg342 : ∀ k : Fin 14, 7498 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 7548 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (342+k.val)-7498) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 356) : 7498 ≤ seedRef (i) ∧ seedRef (i) < 7548 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-7498) := by
  have h := origin7Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7498 ≤ i) (hi : i < 7548) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-7498) := by
  simpa only [show 7498+(i-7498)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-7498) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7548, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs335 : i < 335
  · by_cases hs330 : i < 330
    · by_cases hs328 : i < 328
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
    · by_cases hs333 : i < 333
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
  · by_cases hs340 : i < 340
    · by_cases hs336 : i < 336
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
    · by_cases hs342 : i < 342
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8]
  by_cases h : i<7548
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7548 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7548) hj
    change Sat f (wantedMask (i-7548))
    rw [q]
    exact outGood f good _ hj
