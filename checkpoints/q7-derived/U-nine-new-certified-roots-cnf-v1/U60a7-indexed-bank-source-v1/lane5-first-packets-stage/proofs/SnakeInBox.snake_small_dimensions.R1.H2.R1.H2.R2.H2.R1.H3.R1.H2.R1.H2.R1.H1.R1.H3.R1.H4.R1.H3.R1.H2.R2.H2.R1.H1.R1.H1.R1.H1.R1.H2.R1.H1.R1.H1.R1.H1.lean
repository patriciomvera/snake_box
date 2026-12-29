import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x66e800c004, 0x6f5c49004d02480d4028005, 0xdeb81c40c202d0100038018008, 0x8440a00300100038018008, 0x8640a00300100038018008, 0xe004001840b804f018007c018008, 0x66e84320c004302000a004101c00b4018008, 0x15008003401040780380148090040008, 0x4a015006801b80a4048008, 0x1bd7cdd097410c0800280104070008, 0x5200d0055028012408c008, 0x290110048014009, 0xc30248048014009, 0x1bd6dc985c01e007103601a00c2009, 0x33d19ba054028810c009, 0x112009, 0x35359e80e403e4186009, 0xdeb82a00d0055024811c06a02d014808802400a, 0x361400b, 0xa603300d805c028013408800c, 0xa603300d805c028013409400c, 0x13405a00d, 0xcdd03601aa0c3056826405a00d, 0x13c03e00f, 0xcdd05200de068027813409200f, 0x2f813c09600f, 0x11e00f, 0x3614013, 0x12a015, 0xcdd026010c018, 0x7241ae0d505d02e01400990490228110018, 0x66e845a0d806a83401860b80580230110018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x19bacc686601ae0d505c0264110018, 0xcc03601700a004c8258128018, 0x492018, 0xcdd021803c01c, 0xcdd663413801c, 0x30817409a01d, 0x5801c0080030817809a01d, 0x3535a3f05d027807401e, 0xcdd663413c01e, 0x30817c09e01f, 0x37af9ba05682a00d005001c00b4052020, 0xb0038010006102f01540a0020, 0xb0038010006102f01700a0020, 0x19ba0a003c41860a904001e40c2020, 0x1a9acdd0184074021, 0xcdd0218082021, 0x67a03500f907402d415a0a204c8218050022, 0x186023, 0x1a80b4052025, 0x14a025, 0x9402a00e204901a80b4052026, 0x14e027, 0xd403a01700ad054823405a028, 0x25d07c83341920c305c02a4098028, 0x19e8054028810c028, 0x6a01d00b80548298110028, 0x6a01f20e80548290132028, 0x6a01f20f10548290132028, 0x4b2028, 0x1b670b803c01cc0e407002000e4068030014005a029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x2080e406e029, 0x3c80e406e029, 0x3881a4092029, 0x1c00c303881a40c0029, 0x960152029, 0x4ba02c, 0xb803c0100071027813405e02d, 0x1c406202d, 0x2080f406a02d, 0x30c15006002480e807002d, 0x10007c830c15009903401800b204f026812407402d, 0x10007c83c41860a804c81a00c0059026812407402d, 0x7302e00f0068030c15a08003881a009202d, 0x22107f83e01c00d006603241860b905682640e2061028013c09a02d, 0xb803c010007f038813c09a02d, 0x5c010007103701a009a02d, 0x5c01e008003881a009a02d, 0x6d9c2e00f004001a009a02d, 0x3881b409a02d, 0x7302e00f0068030c15a08003881a00a002d, 0xd2005001860b905482640c202d, 0xdb3873018609d03901c40da02d, 0x5682ac14a02d, 0x5e82b414a02d, 0xd0a679c35c0ee05f02a811c02e, 0xd0a679c15c02e, 0xa804c8258124033819802e, 0x3881bc09e02f, 0x3f81c40de02f, 0x5f82bc14e02f, 0xb802000e206e03601a00a0030, 0x2580b803c010007d03881a00a0030, 0xd20684c4900e006082f4080034, 0x1a40d0986d01e80bc05c02c8148034, 0x30c168034, 0xd20684c168034, 0xd20684c16c036, 0xd4d690016c036, 0x6183001000790300124074038, 0x3481a1305b02d0082039, 0x172039, 0xd4d030008003a, 0xef07383300f106182e015209f02c813809203a, 0x1b66cf403a810c07103501a409203a, 0x7381fe0d0061823809c03a, 0xd85033809c03a, 0x1bd60b803c0186080034014009e03a, 0x1b66cf403a810c07903881a80d203a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0xd4d030010c040, 0x2c8154092045, 0x6a68190048, 0x1c40a2049, 0x2c815c0aa049, 0x3081640aa049, 0x3c81640aa049, 0x2020c306081e00aa049, 0x3081640ae049, 0x3c81640ae049, 0x3c81840b2049, 0x1c00c303881a40c0049, 0x33740f806181c40d2049, 0x192049, 0x9201e20c906182a40e204c, 0xe603701a00cd065031011804c, 0x3980ec068030c15a04c, 0x358c1cc078830c15a04c, 0x6b1819804c, 0x3e81740aa04d, 0x12405c01e208003881b80d004d, 0x2e00cd04001c40d004d, 0xa8419a04d, 0x7703a01b00c9061823811004e, 0xe703b81a00cf065031811c04e, 0xa804c8258124033015c04e, 0x358c1ce078830c15e04e, 0x7381dc0de067832818c04e, 0x6b1819c04e, 0x3f81c40de04f, 0xa8419e04f, 0x5c01e008003881b00d0050, 0x1c40c2051, 0x1a2051, 0x6c281a8054, 0x3c81840b2055, 0x19ba0cc03201860b805482700b2055, 0x6c281ac056, 0x3c81840b2057, 0x1ba05d, 0x1be05f, 0xdb367a01d40e407002180d4060, 0x6d981d40e607203800d4060, 0x70030c0e6060, 0x1bd607002e810c060, 0x6f5c1c00c3050027811c060, 0xdeb0380186060, 0x19ba07f837c1aa0cf0618264100061, 0xff06182e015e061, 0xe006181e40e2069, 0x1d2069, 0x18606b, 0x1de06f, 0xa801e2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1f2079, 0xdeb6e4c1fc07e, 0x202081, 0x43a0ce057027811e086, 0x34c0e605b02b814e086, 0x353422107f03f0174086, 0x1b6708083e4182086, 0xdc967a01d4086, 0x186087, 0x8c41a00b00500238118088, 0x9603500e805c02a4148088, 0x3900d80680324186088, 0x11e089, 0x2a4132089, 0x324132089, 0x1a2089, 0x18608b, 0xe603b01b80d0066832818808c, 0x33415a08d, 0x27c12e08f, 0x7782bc14e08f, 0x33c15e08f, 0x1a208f, 0x186093, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x37413a095, 0x5b827c132097, 0x6b82dc132097, 0x2fc13e097, 0x7b82dc14e097, 0x6c035419a0c305e028013a099, 0x7501b80d806a830c13a099, 0xdb02f81700b7059029813e099, 0xcdd6634142099, 0x5c82d4152099, 0x6082e4152099, 0x7c82e4152099, 0x7c82e416a099, 0x3ac0f906b830c16e099, 0x7c8304172099, 0x3900f106c0324186099, 0xcdd663413c09c, 0x13e09d, 0x6082f415a09d, 0x7f830417e09f, 0x7002000c105f02f01700a0, 0x1860a3, 0x9741da0a5, 0x5b82bc1520a7, 0x2c415a0a9, 0x7883a41920a9, 0x7c83a41920a9, 0x4ba0ac, 0x7e83e41b00d5066830c1820ad, 0x7e83b419a0ad, 0xa804c825812403381980ae, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x6c81680b3, 0x6c816c0b3, 0x4ca0b4, 0x7e83e41ea0b5, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x4420fe07e03c81d40ba, 0x1860bb, 0x8083f41f20c1, 0x8083fc1f20c1, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x8741fc0f806f03601ae0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x3900e806c032418c0c4, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0x7e83e41ea0d5, 0x5420f0, 0x1bd6dc984041f20f1, 0x37ae129, 0x420141, 0x432141, 0x37ae141, 0x37ae149, 0x41214d, 0x43014d, 0x37ae14d, 0x42a161, 0x430161, 0x410171, 0x422171, 0x428171, 0x430171, 0x37ae171, 0x438199, 0x45a199, 0x462199, 0x43a1a7, 0x4521a9, 0x4621a9, 0x4521af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4521cf, 0x4421d5, 0x43a1d7, 0x43a1df, 0x4461f1, 0x4501f9, 0x4601f9, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x37adb67, 0x37adbc1, 0x12404001f20d806a830c1820b804c8100074034, 0x8841f20d806a830c16a099, 0xe083e41d20d806b83541860ad05402640a003a01a80b4040008, 0x140078030c1800b605a018407402d, 0x7581fe0d806b830c13e099, 0x66e84421d607f83e01b00d706a830c168099, 0x8843ac10106c035c1aa0c3, 0x30c0e003a, 0x8843f010007c83a01b00d706a830c1700a9, 0xc304781fc0de03a, 0x66e81b80d806a830c17009d04401e40c2059, 0x61820408203a, 0xfe07e030c10203a, 0xdeb030c10203a, 0x7501fa0f906c035418609d, 0x7c030c10203a, 0xde06e4f5340e905481840b2057, 0xeb03fc1f20d8061812408e007, 0x97018603a, 0x36418603a, 0x35419a0c3060827413203a, 0x1c00618204074018, 0x618160074018, 0x3820cc0618204074018, 0xeb03341860810308124074018, 0x49022d06c03341920c305c02c0140099, 0x3820d10618204074018]
def ts : List Step := [⟨0x7041aa0c304f8204074018,56,0x1a4019c01b8040006c013001d00de017a0524076001f01ce04f809e80e0026a03fc09b013800e80510024011e02440480059010802940308073014f02aa01e00ab00d9029803ac03b01480248034c07f001d00e603cc05c002402a004e409d010002a804bc0908157⟩, ⟨0x3820c304f8204074018,69,0x64006a03bc004014901da01a0031806502820360008809b0074002803d009a0130056006e00e0006604d407f801b002401200a78153023c047c0910118021004300a50010026c04e003a0129024601e40408155025e048403a814400f005580aa00d9029803ac03b01480248034c07f001d00e603cc05c002402a004e409d0100⟩, ⟨0x1c10618204074018,66,0xa70000029200040740066010a030406400cb0038002801000980178034006e80a301b605640ab808102aa01e403c01560184055006c80eb0020043003b014c0294052007b00f8026a03fc09b013800e801d40a200e6029e054001200d3003a02e003980f3027204e808000fe025604880948123025e048408c0124⟩, ⟨0x70418609e02a8124074018,45,0x890158004c00a808b028c021c030804f018c016008b010f0146020405080a0014401dc03d80fa01f603f0054807501cc0128024014f01a6007405c0153025604880ad00790288036c03980f3027204e808000fe⟩, ⟨0xe083e41860c104f0124074018,57,0x46009a001401d00f500de02f405e00bf016a02740100088029603440648151002c02600ad802901b6038009b813501fe04d809c007400ea03980250048029e05100a800d301fc054c0970122025a048c08c012402b40030009001b01b2007403980f3027204e808000b8⟩, ⟨0x3820f906a830c1820b8034816409203a,26,0xa2809b016c00e803f006e008a020405400b801c003f00548136027001d009c813a020003cc03a814402a004880998125⟩, ⟨0x1c107c83541860c10308124074018,45,0xf0020a04fc07900bd0282050c011009b00fc00c007e00fd01fc0120073014f02a604bc0908118024804cc092800c0024006c03c814401b20570033013e0244007403980b802a004d407f8074027204e808000f3⟩, ⟨0x38210007c830c1500680300124074018,33,0x4e010e00fc01d00e0026c04e003a004801cc053c00e8073027204e80800153025604880ad00790288028005480fc01f603e80508116014401d407980b8⟩, ⟨0x6182a41000680300140074029,18,0x558134007e011c0a20048029e028005480fc01f603e80508116014401d407980b8⟩, ⟨0x1c107c83c41aa0c30608124074018,58,0x2d805900bc02a8036803d0114021c07f813800e80120073014f004804ac091011b023a04b409181300242045805100ce0186008405e81180248054006980fe02b805800af80b6014001d405480fc01f603e80af015d01b2007403980f3027204e808000b802a601e40a2015a⟩, ⟨0xe083e41aa0c30608124074018,39,0x39c04400ad00a801880b0803e02c0057c05b011601420280051015e02ba03e807d80fc01fa02a403a80e6009401200a7815002a6056803c814401b2007403980f3027204e808000b8⟩, ⟨0x7041f20c30608124074018,24,0x2be020403e807b013402600b100dc02b8036403a8144003a01cc07981390274040005c01530230049004180b0⟩, ⟨0xe083e41860b802a8124074018,39,0x10c01d00680134036000480dc013602880ad807a00f6038009b013800e801d40a7801d00e603cc05c0153025e048408c012402b4020c0060012003601e40a2006c02c604e409d0100⟩, ⟨0x30c1500800248104074035,23,0x1c0208034008a00e80700136027001d00a2000c0024006c018807301e604e409d01000170012c024014f⟩, ⟨0x7041f20c305c0124074018,44,0x1201a805100cc00fc036c04d80c90044008401000bd02ca019809f009802c804d407f807400ea053c0a800d3003a02e003980f301fc054c0910118024805680060012003601e40a2006c02c604e409d0100⟩, ⟨0x3820f90618124074018,18,0x33016501ae03580b3006c02c604d407f8074003a01cc07981390274040005c015a⟩, ⟨0x7041860b80308124074018,56,0x11c024800c00aa0114021c0278116021802f005f80020278008800b00af01360260040007e00f600c007b80f801fc02dc09b013800e803f002400e6029e0540012001d0170054c0958122025a048c08c012402b40030009001b0104059c0a2007301e604e409d0100⟩, ⟨0x3300d706a830c17007901d00e4052018,20,0x460334065006700ca0110021013501fe01d00a800d3003a02e003980f3027204e808000fe⟩, ⟨0x7041860b80540124074018,30,0x2601690136026003f807c015c02800b400fa01f603f005480750090053c0a981180248059c01d00b801c004d809c0074027204e808000f3⟩, ⟨0x3820c30540124074018,29,0x13c015e00b00400030009801ac0b5003a01c002dc09b013800e802e007e004801cc053c0a980790104059c0a2007301e604e409d0100⟩, ⟨0x37ac0f8061816409203a,15,0x20005780a4027802dc09b013800e804e409d010001e602e007e0075⟩, ⟨0x3820c303c8124074018,23,0x1a406a806b0044026c04c007f00f8020007f0153023004900ad00bd02d6007403980f3027204e808000b8⟩, ⟨0x1c10618124074018,26,0x2b8168013e02b80b6810b02d805ac0b380fa01f802a409b013800e801d4024014f003a01cc07981390274040005c0153⟩, ⟨0x33741600a6038019808604001b00c2050027813401e00c,6,0xa0019004e00a00128017⟩, ⟨0xe0830c074018,64,0x130008804c809b015e015c0a68010001c00100b7803002200434052013c021404500890116022a014c00a805500e002200818102012e02a005d80da020202f803c016e02b404600948124024603d807000f701fc02dc09b013800e803f003a804a0090053c0a20150003a01cc07981390274040005c0153⟩, ⟨0x21d07c035c186099030817c09e03a,13,0x141005403e4015809e01fc01cc0798139027404000a8012f⟩, ⟨0x2c00c305c02200f20610278134074018,29,0x147004c0274014002e02e2045c011009b0130027004c80b001fc01d40a8001d0170054c0a90170006001cc07981390274040004b0144⟩, ⟨0x6f002c0140068830c0c204f02680e8030009,56,0x1e8037c0a000f200c00388053005d01d20168077003b017400c808e012a024e039400800af02e4015c07e80b701f80120073014f0048034c00e80fe02e0003c00700e0017004d809c007400e603cc01f000b006604080818106020801e00060012003604e409d0100⟩, ⟨0x3780171068830c0c204f02680e8030009,5,0x1730220042808a0115⟩, ⟨0x1bd6068830c0c204f02680e8030009,38,0x6b00a6015e017005880a7009201440388174020803fc05b80fc00ea01200a7801d02a405c004b01440278003807000b8026c04e003a007301e601e00060012003604e409d0100⟩, ⟨0x37ac170078030c1520610278134074018,30,0x6b00a6015e017005880a70092014403880ff016e04d809c007401f801d4024014f003a01cc07981390274040005c015202e002580a2013c⟩, ⟨0x3780171068030c0c204f02680e8030009,60,0x5a026001580c90052036c06180b9007003940578021004005c802b81100214045008a8137026a03fc05b80fc00ea0120069801d01fc05480b80030012c0510005803301c6003807000b8026c04e003a007301e603980a78119023804a805d800f02a001e00060012003604e409d0100⟩, ⟨0x6f5b72625d11888743e00f907883a01b00d006702a41400990440218050018,17,0xc40166030c07500b901c200ec01c0021020e00f006b004801c6039808c811c⟩, ⟨0xdeb030c0c204f02680e8030009,62,0x2800b10044024c04d809800a4027004c8072015e05e004a008c01c802ac0bb017702620464094012a024c049c05d8175015202dc07e0075009003980a7815001a6007407f015302a405c004b0144027804ec007800b0066003807000b8026c04e003a007301e601e00060012003604e409d0100⟩, ⟨0x6f5839c17006181e40c204e02680e805e018,32,0x14a02c4048805f01540260029009900e403dc07c00a9016e04d809c007401f80510024014f003a01cc07981390170054c0a901700276024809d0100⟩, ⟨0x1bd60e483e41e20c305700e8030009,40,0x19e02d0078803b0042041c06b00fb016e03f00a800d3003a03f8007800b006604680930119023804a8099012901c8003807000b8026c04e003a007301e601e00060012003604e409d0100⟩, ⟨0xdeb03c418606102680e8030009,38,0x89810902f400bc057817b00b8024007f80b701f805480b800300278003807000b8026c04e003a007301e604b009300bb020602480bc800f02a001e00060012003604e409d0100⟩, ⟨0xdeb030c0f206102680e8030009,45,0x570214008808a809b0130003404e009900e403f805480b701f800740a9813b001c038005c0136027001d003980f300aa01200a78144023204a805d8103012405e4007815000f00030009001b027204e8080017c⟩, ⟨0x6f5818606102680e8030009,62,0x6080cb011e036c06280c30172038407700380042008001e003201ac0394057817d020c05f008e0119025604a809380bb020602480bc80f601f002dc07e004802a00090069801d01fc04f00078078001800f800580330024006c071800e01c002e009b013800e801cc079813902740400073014f⟩, ⟨0x12e83e41920c30548264098028,5,0x3901ac022009d0100⟩, ⟨0x37ac0c303080e8030009,49,0xd40044050804d809801380264057817f016a03a00430119025e04ac0950126024e02ec081008802fc01e0007000b0018003c07000fe0066006c00900b7026c04e003a00fc01cc053c0a8001d00e603cc09c813a020002e00a9813c⟩, ⟨0x1ae0d5064830c1520680308130074018,33,0x1130212015802b812b003c049c05d81020108022006000c700e80120073014f02a0009006980fe02a405c004b0144017c007403980f3027204e808000b8⟩, ⟨0x3241860b905481a00c204d01d0060018008,38,0x4680aa01c805bc00d005201160254001811502220438084800600d8015c06a806b00e801d4025015002a405c00180096017c007403980f3027204e808000b800aa01200a78144⟩]
def os : List (Nat × Nat) := [(344,0x7041aa0c304f8204074018), (345,0x3820c304f8204074018), (346,0x1c10618204074018), (347,0x70418609e02a8124074018), (348,0xe083e41860c104f0124074018), (349,0x3820f906a830c1820b8034816409203a), (350,0x1c107c83541860c10308124074018), (351,0x38210007c830c1500680300124074018), (352,0x6182a41000680300140074029), (353,0x1c107c83c41aa0c30608124074018), (354,0xe083e41aa0c30608124074018), (355,0x7041f20c30608124074018), (356,0xe083e41860b802a8124074018), (357,0x30c1500800248104074035), (358,0x7041f20c305c0124074018), (359,0x3820f90618124074018), (360,0x7041860b80308124074018), (361,0x3300d706a830c17007901d00e4052018), (362,0x7041860b80540124074018), (363,0x3820c30540124074018), (364,0x37ac0f8061816409203a), (365,0x3820c303c8124074018), (366,0x1c10618124074018), (367,0x33741600a6038019808604001b00c2050027813401e00c), (368,0xe0830c074018), (369,0x21d07c035c186099030817c09e03a), (370,0x2c00c305c02200f20610278134074018), (371,0x6f002c0140068830c0c204f02680e8030009), (372,0x3780171068830c0c204f02680e8030009), (373,0x1bd6068830c0c204f02680e8030009), (374,0x37ac170078030c1520610278134074018), (375,0x3780171068030c0c204f02680e8030009), (376,0x6f5b72625d11888743e00f907883a01b00d006702a41400990440218050018), (377,0xdeb030c0c204f02680e8030009), (378,0x6f5839c17006181e40c204e02680e805e018), (379,0x1bd60e483e41e20c305700e8030009), (380,0xdeb03c418606102680e8030009), (381,0xdeb030c0f206102680e8030009), (382,0x6f5818606102680e8030009), (383,0x12e83e41920c30548264098028), (384,0x37ac0c303080e8030009), (385,0x1ae0d5064830c1520680308130074018), (386,0x3241860b905481a00c204d01d0060018008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 344 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x4b9256527e93e49724412088dd468a24d124874420200cfc87da3e51f00f7076f3b09d04e7271d38d9bc0dae5ec2e81728b865ba2d916bcb044eb23f91b48c446021f0fd07e23d81e70e506f636e1b60da86c43441a08c6c6002df1640a5450827713a89c0152010 else (if page<2 then 0x7aa3d4dea2f507a7bd39e8ef3d777b8b5ab6d596ac34d9a3ed1e68e3451a24d02676b36d916c71637309984ac1e5e22e55726b7a5bb2dbd6bab5a5a62c0d602af55792b995baadc56d2b655a8ad2567aadd56caab551aa7552ea9251a28053d299b4cd264932298f else 0xac0d5ceae556aaabd51aa434ffa41d1ea8ef474a2ad0f686d421a0f50767c53e19f04c8a6172f2973c98649f2228eac71a3831b18d7466e3231558a9450e27d13788ac3ce1990bd8554262125090846c1ee0df047818c0b20490147fb3fd5faafbb7bf3dc9ebaf56)) else (if page<4 then 0xc9764b725992bc9564a724f920c8d646722f916c6e634f1798bac49e1ff0eb872c3761af0af850c25e0fb04f826bfddf7af9d78fb9e5cb2e116fdb795b7adb16d5b68db1ad8b6c2b59daa6d496a0b3f59e6ce766fb1e58cec6162fb0557eabe35eeaf2d6fab4d594 else (if page<5 then 0xe24711b88bc41e2070cf863c2ee16f0b3857c12e01f0077ddbceddeeee375dbabdd36e7b739b9bdcd6e67719b8bdc56e2370fb72db6ed9f6c7b53da8ed23683b40d9e6c53627b12d88ec3f5f5af9d64eb23589abcd54eaa354da68d1968bb3a797ecbd65e7265930 else 0xef977c7be1defef37797bbfdd7ee0f6ffb51d8dec5f623b0dd62ead7553a7fcf6e7671b78d5c4c))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 61, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 317) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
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
theorem origin1Pg317 : ∀ k : Fin 6, 7234 ≤ seedRef (317+k.val) ∧ seedRef (317+k.val) < 7282 ∧ seedMask (317+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (317+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 317 ≤ i) (hi : i < 323) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg317 ⟨i-317,by omega⟩
  rw [show 317+(i-317)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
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
theorem origin4Pg323 : ∀ k : Fin 1, 7367 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 7409 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (323+k.val)-7367) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 324) : 7367 ≤ seedRef (i) ∧ seedRef (i) < 7409 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-7367) := by
  have h := origin4Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7367 ≤ i) (hi : i < 7409) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-7367) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 7367+(i-7367)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-7367) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg324 : ∀ k : Fin 1, 7409 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 7457 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (324+k.val)-7409) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 325) : 7409 ≤ seedRef (i) ∧ seedRef (i) < 7457 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-7409) := by
  have h := origin5Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 7409 ≤ i) (hi : i < 7457) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-7409) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 7409+(i-7409)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-7409) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg325 : ∀ k : Fin 1, 7457 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 7498 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (325+k.val)-7457) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 326) : 7457 ≤ seedRef (i) ∧ seedRef (i) < 7498 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7457) := by
  have h := origin6Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7457 ≤ i) (hi : i < 7498) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7457) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 7457+(i-7457)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7457) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg326 : ∀ k : Fin 3, 7498 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 7548 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (326+k.val)-7498) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 329) : 7498 ≤ seedRef (i) ∧ seedRef (i) < 7548 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-7498) := by
  have h := origin7Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7498 ≤ i) (hi : i < 7548) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-7498) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 7498+(i-7498)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-7498) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg329 : ∀ k : Fin 5, 7548 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 7595 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (329+k.val)-7548) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 334) : 7548 ≤ seedRef (i) ∧ seedRef (i) < 7595 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-7548) := by
  have h := origin8Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7548 ≤ i) (hi : i < 7595) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (i-7548) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 7548+(i-7548)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt8 (i-7548) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg334 : ∀ k : Fin 2, 7595 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 7631 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (334+k.val)-7595) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 336) : 7595 ≤ seedRef (i) ∧ seedRef (i) < 7631 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-7595) := by
  have h := origin9Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7595 ≤ i) (hi : i < 7631) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (i-7595) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 7595+(i-7595)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt9 (i-7595) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg336 : ∀ k : Fin 8, 7631 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 7667 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (336+k.val)-7631) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 344) : 7631 ≤ seedRef (i) ∧ seedRef (i) < 7667 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7631) := by
  have h := origin10Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7631 ≤ i) (hi : i < 7667) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7631) := by
  simpa only [show 7631+(i-7631)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7631) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7667, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs325 : i < 325
  · by_cases hs323 : i < 323
    · by_cases hs317 : i < 317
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
    · by_cases hs324 : i < 324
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
  · by_cases hs329 : i < 329
    · by_cases hs326 : i < 326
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
    · by_cases hs334 : i < 334
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs336 : i < 336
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
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<43) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<43) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State11]
  by_cases h : i<7667
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7667 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7667) hj
    change Sat f (wantedMask (i-7667))
    rw [q]
    exact outGood f good _ hj
