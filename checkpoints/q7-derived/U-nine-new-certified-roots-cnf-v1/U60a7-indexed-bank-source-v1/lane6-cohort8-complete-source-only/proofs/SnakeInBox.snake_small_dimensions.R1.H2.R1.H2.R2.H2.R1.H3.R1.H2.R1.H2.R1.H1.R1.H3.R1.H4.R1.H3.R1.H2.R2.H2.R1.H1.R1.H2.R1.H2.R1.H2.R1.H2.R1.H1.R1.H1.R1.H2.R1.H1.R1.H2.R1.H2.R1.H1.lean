import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xd7a888400c004, 0x34280ae03380a404e004, 0x34800b603380a404e004, 0x10e004, 0xa4012005, 0xb401a005, 0xdeb83a01b00cd05481c4030005, 0x21502080e8042005, 0x46005, 0x12400d404a005, 0x24809602b00fa07103000b4052005, 0x66ec2500a803400e005a005, 0x1780a404e007, 0x9402a00d006701b80a4032008, 0x15003801800a4046008, 0x9401a00700300148098048008, 0x9401c40ce03801b80a4048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x12c04a00e206501680a404c008, 0x9402a00d003801800a404c008, 0x33760a803400e004c008, 0x9702500a803380dc052008, 0x15004a015006801e80e0052008, 0xa4032009, 0x9601b007803001680a804800c, 0x492018, 0x1a9c06000e8042019, 0x104042019, 0x1c80dc052019, 0x2080e4052019, 0x66ec2500a803400d405a019, 0x4c825c12a019, 0x13c09c049022803c01c, 0x198d04f027003c01c, 0x4601c, 0x2080f405a01d, 0x4900c0030010407a01d, 0x3f810407e01f, 0xa0030010004101a80b4052020, 0xa0030010007d02080d4052020, 0xa003000fe07102080e005e020, 0x96028008002080f006e020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x6d9c1e00e006002000fe06802c8140082020, 0x1bd7d7a83c01c008003881a00b0020, 0x1800a20430184044021, 0x184082021, 0xa2021, 0x1a41060026010c021, 0x68ff3760f807901e0074022, 0x36179bb03e81980c8022, 0xcf466ec144022, 0x13c023, 0x442023, 0x35ea023, 0x3280b4052025, 0x3680f405a025, 0x5680f405a025, 0x248060018007a025, 0x34819e705b02b8052027, 0x69033ce0ff06082fc052027, 0x33d21ae06781bc07e027, 0x14e027, 0x5c02a410e028, 0x6a01d00b80548298110028, 0x66ec150028, 0xcf466ec162028, 0x66ec4901a80728324170028, 0x4b2028, 0xc405a029, 0x1a1509402a414e08703400d4060029, 0x2080e406a029, 0x4b80c00300104072029, 0x3c8104072029, 0x6d9c18008003c81c40de06d0340184082029, 0x12405c0152080038819409a029, 0x5c01e0080038819409a029, 0x1af515005c010007c03881900a0029, 0x1af507801c40d2029, 0x5c82a414a029, 0x5c82a414e029, 0x960152029, 0x4a805c02b, 0x1ac0d502f01600ae056829011802c, 0x72836019a0c905e02b415202c, 0x67a415802c, 0x4ba02c, 0x2080f406a02d, 0x3e810407a02d, 0x5681b407a02d, 0x342a0f905c82a407a02d, 0x5c01e0080038819c09a02d, 0x5c010007103701a009a02d, 0x6d9c2e00f004001a009a02d, 0x35ea0f003401940c202d, 0xdb385c01e008003e81a00c202d, 0x3e81c40da02d, 0x97015a02d, 0x6b81dc0be057829811c02e, 0x2e016e0af051827c13202e, 0xd0a679c15c02e, 0x67a415c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x96415e02f, 0xb802000e206e03601a00a0030, 0xa800e2031, 0xda02f01700b50590290128034, 0xd20684c168034, 0x6854168034, 0x4ca034, 0x34800ff06082fc138036, 0xd20684c16c036, 0x685416c036, 0x3f810407e037, 0x50018008002080f8078038, 0x5001800710308104078038, 0x5e010007903b01d00d0038, 0x342a2580d403a01ce0ad0548220082039, 0x9240b2039, 0x2a012e03800f2039, 0x172039, 0xcdd833009803a, 0x6c2f483a3f08083040c003a, 0x6c2f483a3f07c01c40d203a, 0x36179bb04301f80f803a, 0x6f5c1e00b8054826410e03a, 0xd4e66ec11603a, 0x6a6b37603a, 0x6a7348203a, 0x3b, 0x1f40da03d, 0x9740da03d, 0x17a03d, 0x1fc0de03f, 0x17e03f, 0x26412e09200c0040, 0x7002000c105a8274132040, 0x1b67d4e0284132040, 0x7001820be05e02e0140040, 0x7002000c105e02e0140040, 0x13207002000c105f02e016a040, 0x66ec180040, 0x6904180040, 0x26412e09201c0040, 0x5c01e007103701a00c2041, 0x304142041, 0x6082f4172041, 0x924182041, 0x960182041, 0x974182041, 0xec07403841aa0cd064823011004c, 0x7301d80dc068033411604c, 0x1a9d0e603b01ca0dc068032415a04c, 0x6a7419804c, 0x1c40a204d, 0xdb385c01e008003881a00ce04d, 0xd7a85c01fc0f004001c40d004d, 0xe703fc1a00cf065031811c04e, 0xd646a6c19c04e, 0x6a7419c04e, 0x1c40a204f, 0x35ea0f004001c40d004f, 0x36ce0f004001b80d0050, 0x353a25c12405c01980a904001c40da050, 0x1af512c03e01e0050, 0x1c40c2051, 0x6b241a8054, 0x3081640ae055, 0x3c81840b2055, 0x6b241ac056, 0x510218100058, 0x600218100058, 0xd6487e02000f907402e00c2059, 0x1b2059, 0x1af5d1f87802000d80678334140060, 0xd858380146060, 0x26412402c4152060, 0x26412e0920180060, 0x6bd41c0060, 0x1b6715005c01e407203881b00d0061, 0xa802e007903881b80d0061, 0x35ea1780b803c01c80e005481e40e2061, 0xd4e89201aa0c906281f40e2061, 0x9241c2061, 0x9741c2061, 0xd85828c0cc064, 0x6bd40cc064, 0x1ca065, 0x6bd41cc066, 0x3f81c40de067, 0x1dc0de067, 0x5c01e008003881b80d8068, 0x1f40ea06d, 0x1da06d, 0x6d9c1e0070, 0x542070, 0x66ec1a2071, 0x1b6707e03c80f8072, 0x35ea073, 0x6d9c1f0078, 0x6bd40fc07c, 0x1fe07f, 0x45a0d806802e01600a20500264110086, 0xcc60248114086, 0x118828813a086, 0x10e828813e086, 0x6082e0152086, 0x1ac7cdd8344192086, 0xcf466ec1e6086, 0x1b66d85e7a3376086, 0x116087, 0x11183841a00cd05682a411c087, 0x33c11e087, 0x126087, 0x146087, 0x37ae1a907802e0152087, 0x67832418e087, 0x1b80d005e02c014009d04a0238118088, 0x12e08c41a00cd056828011c088, 0x6a01d00b805802a4146088, 0xd403a01700b00548298148088, 0x7201d00d8068032418c088, 0xd7a87201d00d80678334192088, 0x7201d00e706c033c192088, 0x324132089, 0x324152089, 0x22207403601a00c9063028812408a, 0x33413a08d, 0x33415a08d, 0x33c15e08f, 0x146093, 0x36c0be05c02dc14c093, 0x5a8274132095, 0x6d817c0b805b82c814c096, 0x492098, 0x28413a099, 0x6d81fe0b805b828c13e099, 0x36c0c105b828c13e099, 0x304142099, 0x6bd4142099, 0x5c82d4152099, 0x6082e4152099, 0x7c82e4152099, 0x5c82dc16a099, 0x110828c13c09c, 0x6082f416a09d, 0x70837419a09d, 0x6082fc15e09f, 0x7f830417e09f, 0x3841820a1, 0x14a0a3, 0x14e0a3, 0x1660a3, 0x6d9f617a3f12c04041820a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x6d9b6160a3, 0x5a82b41520a5, 0x9641720a5, 0x39c18e0a7, 0x3c01580a8, 0x4b20a8, 0x2c415a0a9, 0x9601620a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x6082e416e0a9, 0x7c82e416e0a9, 0x7c83041720a9, 0x7201d00d806803241880a9, 0xd7a83a41920a9, 0x4ba0ac, 0x9701620ad, 0x6082f416a0ad, 0x1af507083641920ad, 0x76839419a0ad, 0x1620af, 0x77839c19e0af, 0x1820b1, 0x4ca0b4, 0x7e830417a0b5, 0x7e01fa0f907b03a01b00b8, 0x26412e09201c00c0, 0x1b6708083c81e20c1, 0x7283341920c5, 0x73835c1920c7, 0x3dc1ce0c7, 0x7281980cb, 0x7e83841ba0cd, 0x1af512c03e01e00e0, 0x1b6708083e41e40e1, 0x6bd41cc0e4, 0x5420f0, 0xdb383f81f80f2, 0x35ea0f3, 0x37ae129, 0x42812b, 0x37ae12d, 0x37ae141, 0x37ae171, 0x37ae179, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x43a1af, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4461cb, 0x4421cd, 0x4461cf, 0x4461e1, 0x4501e1, 0x4501f9, 0x4581f9, 0x4601f9, 0x4ca249, 0xa804b8258, 0x33cd9bb, 0x6bd75399bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x5c028c0d2029, 0x28c0d2029, 0x1af5cdd89602020c1, 0xd7a8884052009, 0xd7a87e02000f907403601700b5, 0x6bd73760a8, 0x2000f9074039c1b00d006482e0152028, 0x35eba1512485001800b90548200082038, 0x35eba1512488c42800d006002c01520880430200082038, 0x35eb9bb12406a01d00c906002e015a08002080e005a028, 0x69044620d806803001600a20440218082021, 0x1a4111885001a00c00580288110086040010407c038, 0x1af5cdd8a804b80b9043010405a029, 0x6bd73762a005c82b0082029, 0x9401a007003501680a404c008, 0x6bd73760f1, 0x6bd73760c8, 0x6bd7376081, 0x6bd42e00f0040018405a029, 0x1bd7d7aea773d20f907803401920c105c02a410e080, 0x35eb9bb0708304170087]
def ts : List Step := [⟨0x1af5cdd8304170087,36,0xee030c060807a009e02f402c00be02d802a005b80b6017002d40b700ca02da04bc0980150025403240a78035020600e009400c702d405ac028004102be03140b48159⟩, ⟨0x1bd7d7a89201e00e00600200082029,16,0x50032c038002d023c00b802c003002d802a005a812e025e01400628159⟩, ⟨0x35eba9dcf489202e00f007083401920a904382000c2029,23,0x39406b011600ae02980b600a8016c02ec081812a019204a008900d501b0035c06d80a2014801400628159⟩, ⟨0x25c0d403a01700b505682a414c088,3,0x37c0828114⟩, ⟨0x1bd7d7ae7a44b80f007403001700a9044021c100060,32,0x14a022001880750196009c02c800a00ae05c8024011b00e0012805a012b025a04b8036012800060368076808000a001040628159012205500a90084⟩, ⟨0xd7ae6ec170087,40,0x1ac039403e011600be044c02c017302e205c0048816f01b6035c05100a400a003b40208080025e05400a7815402a400d40818038018e03140b48159022403900b5015f02d6035406c0084⟩, ⟨0x35ea0e106803341920c605682a411c087,7,0x39406b01160206044806a80d8⟩, ⟨0x1af5cdd897410e068,28,0x180032c05e80a500c2018005400b502ea036c06b807c0144017c052012f02a0053c0af80c7018a05a40ac816a02d601600898084⟩, ⟨0xd7ae6ec4ba087,49,0x1900a8018809600cb000e01d00048068005601cc076806f00ea024402e010f01ea0434088007e02ec001402c012d025c05400a98151029c055c0aa808202a8054801a81030070057c03600c502b204a00b4816b000601ec0ba0084⟩, ⟨0xd7ae6ec10e02d,19,0x228076811b01e80430048016702d8018c097815002be05ac0ba0046029a05dc0940169⟩, ⟨0xd7ae6ec182087,49,0xb8016a05d403e004e017c02f4008000901da01cc03780ca01e804380860110025604bc098015002a4057c063807b02e8001000180d701b602880520050008c05340bb8128018a05640b58169029e05a802b8178006a040c01c0084⟩, ⟨0x6bd7376087,45,0x1230140027c0a20146013803940ba811602e00584048817900ae05e006d80d7014402900280046029a05dc03d817401b00354097012f02a0053c0aa0152006a040c01c0128018e03140b48159022405a80af816b⟩, ⟨0xd7a89202e00f0054820009a029,6,0x5e809e009a01400628159⟩, ⟨0xdb3ea743980f207283841b00d0066832415a0a9039013008203d,7,0x320092005a0136015808b8087⟩, ⟨0x6f5f3d21ae078033c15a08003881a007e03d01c00b4052008,9,0x3f0184003c02d803b025604bc0360128⟩, ⟨0xdebebd753b9e90e483c01c20d006683241800ad05482981480860400130070029,39,0x19008c80e800d401540be812702f8021c044802b02ca059009c015d028a04dc09b0143027c04fc097012a0192039005800ad020602440aa01520214014c05100a400a003140ac80e7⟩, ⟨0x35eb9bb06002e415a029,35,0x3840bf007c02f60288052017000a20148028012f029e031c062816902b20448072016a016002b40bd01610122055003d816b02be054801a8103007004b80a80084⟩, ⟨0x6bd737625d06002c00d0038,38,0x4400cb01840168043002b02ca05900a180e100f8028802f80a4025c04bc0a8014f018e03140b48159022403900b5015f016002b40bd016b012205500a90035020600e002c0084⟩, ⟨0x1af5cdd83001720ad,36,0x5401cc019005c021e03d403f018000b00534023017f021404b80a8015302a205380ab81550104057c09400c502d205640b5817a00f602440aa0152006a040c01c0084⟩, ⟨0xd7ae6ec1800b9,13,0x46029a059c0898181012205500a90035020600e00940169⟩, ⟨0xd7ae6ec172041,55,0x3a002a80dd026e04d80a1813f01c2039c03e016602f6059c0830046012e025004c0095025e054009400c7022403900b500b0015a05e808d00ed01e80288052007e022006080af815702aa02080aa0152006a040c01c015302a20538062815902d605a40a78084⟩, ⟨0xdb3eb2454026412e09202e00f2074033419208c04401e40e40710340164098040,7,0x26405480c4015602d80450092⟩, ⟨0x1af5cdd82e415a029,54,0x7e00b100fa02d40b600580308051c0a000e101ce01f00bd812f02a004a8064815602500448072016a016002b40bd00ca0236043007680f40144029003f01100304057c0ab8155010405500a90035020600e00a98151029c03140ac816b02d2053c0c18084⟩, ⟨0xd7ae6ec4b00b9,40,0x282052007080b100f803f004e80a8024a029c0ae011201c805a805800ad02f40288052007e022006080af815702aa02080aa0152006a040c01c015302a20538062815902d605a40a78084⟩, ⟨0x6bd73760b9,21,0x16c0114015c0898185008c06180c180ed023603d00860182025e054001a81030070057c0b4816b⟩, ⟨0x6f5f5eba9d12403e41e00c906002e01520800308164082029,24,0x294050805780e1024c02980b801560224039005800a2014802d809500c900a004a005400c502b201600b6012f⟩, ⟨0xd7ae6ec0c2029,44,0xfe02140168076017401e40c400330098024c05400b6005e04b8097815002a605440a7015702aa020809500c9029e04a00b500ad02d60244068818702f4057c0aa0152006a040c01c0050018a05a40ac8084⟩, ⟨0x6bd753a1c80b803c01d00d80648220100068,9,0x9e017e027007100e1014402900628159⟩, ⟨0xd7ae6ec492231,36,0xfe0168014805700ce042808c01620056007003c801a025c05400ab81550104031c062816902b203900b500ad02d60244068818702f4057c0aa0152006a040c01c0084⟩, ⟨0x6f5f5eb9e9124073036c1ae078034019e0cd06002e013c09c04302000c004c01c00a4040008,35,0x338075009a004401cc092002600e8032006580850188030801f8040001e00f00128089005600b0095812e025e04a8064806c025002440aa015200a003140ac80b5⟩, ⟨0x37afaf5cf489204622210db06b81e00e8068033c19a0b805482781100860400180070029,29,0x1680018015c0380067000004280598118000c059000e018c025602c0056809101a205500a90050018a05640a280cf020605740bd812f⟩, ⟨0x6bd7376029,52,0x2bc049803780330092012c0c6807c02f6062c0a480d0027404e00a08143027c04fc0c500b5031202880520050025e05400a98151029c04a80a780c7018a05a40ac811201c805a805800ad02d60244068818702f4057c0aa0152006a040c01c0084⟩, ⟨0x1af5cdd8920350039,22,0x938078008a0448072016a012203440c3817a02be05500a90035020600e0089814d008c06380940169⟩, ⟨0x1af5d4e85c01e00e6064831410002d,7,0x27002e8120017e049c0628159⟩, ⟨0xd7ae6ec4901a9,56,0x15202e406400aa016a04740560126024404840b0019000fc062808880e00296050809a8134025e05400a98151029c055c0aa8082025403240ab014f02a8054801a8038018e03140ac811201c805a80af80b0015a05e8081816b030e01600a68046031c04a00b48084⟩, ⟨0x1af5cdd89203500e806483001700ad040010405a028,2,0xc78163⟩, ⟨0x6bd7376248,22,0xc90191022405a80b5809101a2061c0bd015f02a8054801a810300700160089814d008c06380940169⟩, ⟨0x35eb9bb,35,0x41c02101900268044407000cd028603c80c580ed032601600a6810b008c06380c380b0015a05e80b580e4022405a806380c5025005a40af814f02b2040c0978150⟩, ⟨0xcdd89241d00b8044020005a028,49,0x6d027203ac099002200ca037808100ff01fa01980390035004c01a403a002300fe01b8012005a00b2021c015802c00f202b800d809001a20104022004302a20538097015002ae0554041015202a8020c0ab0158032800680768084⟩, ⟨0xcdd89243520c005c020005a029,42,0x3900ec00e8008003f806d00b4021c044806e005600b0013801e003602400a8814e025c05400ab8155010400680768139027404c406c80fd01fc03fc01a8037026405480aa008302ac05600ca0084⟩, ⟨0x66ec4921a905c020005a029,42,0x7d812901ee0470045808e011e01b8080001f021203c404b00d1032c0568082010101b200d409e8037026604c8095815002a605440a7015702aa02080a90154010605580ac0194003403b40a60084⟩, ⟨0x66ec4b80ff06082fc15009c03e80b4052008,21,0x34002c004c01b0071007c03ec0a7012b02a0055c0aa8082010605580ac0194018c05340848084⟩, ⟨0x337624905e82e016a0a8043010005a029,45,0x390178004400b007201de03dc0ad0035027400dc09d813c011e066003f80cc023e04a40840113023803e008a8151029c04ac0a800ed0298006000d00d301a8055c0aa808202a40550041815602b006500480084⟩, ⟨0x66ec4920be05e02e01500a002000d005a029,38,0x1c80bc0022003403900ec004001b40ad00ff01fc03f401a813a006e04e409d813c011a04ac0a8015702aa02080a9015401da006000d009000dc020c0ab0158032805440a70084⟩, ⟨0x6d9f37624905f82f01700a80518100068029,36,0x2a007401e807201f403c007b80eb00da04e809c813b02780238080015a01fe03f40a9815702aa020800c001a0212024004600ed00dc020c0ab0158032805440a70084⟩, ⟨0xcdd89241500a20430200060029,13,0x79001c02b401a815202a8020c0ab01580328006000d0084⟩, ⟨0x19bb12482e01500a3043010005a029,24,0x33606680cc808c01da03500ab8155010405480aa006e003e056800d012b02a0020c0ab0158032805440a70084⟩, ⟨0x19bb12483241700a8043020005a029,67,0x37007400ee01d603e407300a10164008403e00a30150019408c005e00d600040010026011000a405e007f018c00e801c802400b4005c043800b002a0048015802c003c007004b819d00dc007c0ad00e9033803480a8814e025604b8097815002ae0554041008102a8020c0ab01580328038c0768047003000680848084⟩, ⟨0x3376087,11,0x2001a800301b205480aa008302ac05600ca0084⟩, ⟨0x66ec4920e806482e010002d,35,0x46006f0066006a01a4011807f00480168015802c003c006c04800d1033c065c0ca814e025c05400ab8155010405480aa008302ac05600ca019f0034038c0768084⟩, ⟨0xcdd82e415209904000b4052019,15,0x9c037001b012003cc07a0151029c04b80a8008302ac05600ca0084⟩, ⟨0x337624905c820005a029,30,0x100bc01ec00e4037000b0024005000f815b0338068400c004702a20538095815002ae0554041008302ac05600ca019f003403b403d8084⟩, ⟨0x3376249074032410002d,22,0x2c802b00dc006c04800f301e8010c0d1007b034003b400d0151029c04b80a8008302ac05600ca0084⟩, ⟨0x12c050010004101c00d405a019,4,0x56016400e0097⟩]
def os : List (Nat × Nat) := [(367,0x1af5cdd8304170087), (368,0x1bd7d7a89201e00e00600200082029), (369,0x35eba9dcf489202e00f007083401920a904382000c2029), (370,0x25c0d403a01700b505682a414c088), (371,0x1bd7d7ae7a44b80f007403001700a9044021c100060), (372,0xd7ae6ec170087), (373,0x35ea0e106803341920c605682a411c087), (374,0x1af5cdd897410e068), (375,0xd7ae6ec4ba087), (376,0xd7ae6ec10e02d), (377,0xd7ae6ec182087), (378,0x6bd7376087), (379,0xd7a89202e00f0054820009a029), (380,0xdb3ea743980f207283841b00d0066832415a0a9039013008203d), (381,0x6f5f3d21ae078033c15a08003881a007e03d01c00b4052008), (382,0xdebebd753b9e90e483c01c20d006683241800ad05482981480860400130070029), (383,0x35eb9bb06002e415a029), (384,0x6bd737625d06002c00d0038), (385,0x1af5cdd83001720ad), (386,0xd7ae6ec1800b9), (387,0xd7ae6ec172041), (388,0xdb3eb2454026412e09202e00f2074033419208c04401e40e40710340164098040), (389,0x1af5cdd82e415a029), (390,0xd7ae6ec4b00b9), (391,0x6bd73760b9), (392,0x6f5f5eba9d12403e41e00c906002e01520800308164082029), (393,0xd7ae6ec0c2029), (394,0x6bd753a1c80b803c01d00d80648220100068), (395,0xd7ae6ec492231), (396,0x6f5f5eb9e9124073036c1ae078034019e0cd06002e013c09c04302000c004c01c00a4040008), (397,0x37afaf5cf489204622210db06b81e00e8068033c19a0b805482781100860400180070029), (398,0x6bd7376029), (399,0x1af5cdd8920350039), (400,0x1af5d4e85c01e00e6064831410002d), (401,0xd7ae6ec4901a9), (402,0x1af5cdd89203500e806483001700ad040010405a028), (403,0x6bd7376248), (404,0x35eb9bb), (405,0xcdd89241d00b8044020005a028), (406,0xcdd89243520c005c020005a029), (407,0x66ec4921a905c020005a029), (408,0x66ec4b80ff06082fc15009c03e80b4052008), (409,0x337624905e82e016a0a8043010005a029), (410,0x66ec4920be05e02e01500a002000d005a029), (411,0x6d9f37624905f82f01700a80518100068029), (412,0xcdd89241500a20430200060029), (413,0x19bb12482e01500a3043010005a029), (414,0x19bb12483241700a8043020005a029), (415,0x3376087), (416,0x66ec4920e806482e010002d), (417,0xcdd82e415209904000b4052019), (418,0x337624905c820005a029), (419,0x3376249074032410002d), (420,0x12c050010004101c00d405a019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3739b6cdb46af3531a94d3067333719accbe65c32698c0c4c61930117e8bba5cd2e49704b705a62d11640aa65472959494a46512252924c91e47d23c11384c220c0e2070c3721b80db06c035e1ae0d38690324119051025c11007b03d01b80aa04800f005802a009 else (if page<2 then 0x54a29f54daa63521290546ea2c50da7e13ee9e74ed27653b09a24cfa6792ca92d490244d1fc8f9478a3c11ca8df455225911c88a43ea1e90f286943421990a484141e20e10487fd3fb1fc4fdc7db3e01ef8f7a79c3c11e04ec675739d1ce0e6e7353991c58e206ed else 0x7a2bcdde22f08776bbadd76eb9759babdd46e957463a25cf4dfe6f9b795bc8dd16e136f5b76d756b6b595ab8d376953495a48d13667331d978caf65031e58e2b8f5c72e3570cb855a5aced670b365982c79636b0257fab91596ac855b2ac9562aa2550aa79534a98)) else (if page<4 then 0x9f84f8a7c33bf9d04e6a70d3809b2cd1e6893439a04cda66332b9954ca264f2e295d4a3251727a92348e24251ff8fdc7c23db1eb8e747363871ab8ca461a2e91448a144de24310087f43d61d30de86ec3261750b185342660d505c82940e206cf997cb3d6dea8f52 else (if page<5 then 0xbee5f6ef977cabe4dedaf637a4bcfde66f2f796bca5e4ef2576fbaddbc2d796b4b57d9fecf3674b1ad8b6c435d2ae05686b25575aafd54aa4b4f1a72535298b4c0a5852be94b4a3a50d23e8ff478a3951c68d746aa33d18e8c1459a2ad0ba8373ff9ff4fee7f53f4 else 0x6d0367bb3ad9becdb667b0fd666b2b577a92d48ea43517a82d36e9274239faccb65030dd86bc3561a70d1865c32618f0c5860c2f61770a384fc22610f085818c0bdfbefd17e3bf05f7efbd7dd))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6264 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6264 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6264 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6264 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6264 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 26, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 346) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg346 : ∀ k : Fin 1, 6440 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 6487 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (346+k.val)-6440) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 347) : 6440 ≤ seedRef (i) ∧ seedRef (i) < 6487 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6440) := by
  have h := origin4Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6440 ≤ i) (hi : i < 6487) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6440) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6440+(i-6440)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6440) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg347 : ∀ k : Fin 1, 6532 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 6588 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (347+k.val)-6532) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 348) : 6532 ≤ seedRef (i) ∧ seedRef (i) < 6588 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6532) := by
  have h := origin6Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6532 ≤ i) (hi : i < 6588) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-6532) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 6532+(i-6532)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-6532) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg348 : ∀ k : Fin 1, 6588 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 6665 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (348+k.val)-6588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 349) : 6588 ≤ seedRef (i) ∧ seedRef (i) < 6665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6588) := by
  have h := origin7Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6588 ≤ i) (hi : i < 6665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6588+(i-6588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg349 : ∀ k : Fin 1, 6665 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 6717 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (349+k.val)-6665) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 350) : 6665 ≤ seedRef (i) ∧ seedRef (i) < 6717 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6665) := by
  have h := origin8Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6665 ≤ i) (hi : i < 6717) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6665) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6665+(i-6665)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6665) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg350 : ∀ k : Fin 2, 6717 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 6768 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (350+k.val)-6717) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 352) : 6717 ≤ seedRef (i) ∧ seedRef (i) < 6768 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-6717) := by
  have h := origin9Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6717 ≤ i) (hi : i < 6768) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-6717) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 6717+(i-6717)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-6717) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg352 : ∀ k : Fin 5, 6768 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 6814 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (352+k.val)-6768) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 357) : 6768 ≤ seedRef (i) ∧ seedRef (i) < 6814 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6768) := by
  have h := origin10Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6768 ≤ i) (hi : i < 6814) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6768) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 6768+(i-6768)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6768) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg357 : ∀ k : Fin 3, 6814 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6871 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (357+k.val)-6814) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 360) : 6814 ≤ seedRef (i) ∧ seedRef (i) < 6871 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6814) := by
  have h := origin11Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6814 ≤ i) (hi : i < 6871) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-6814) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6814+(i-6814)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-6814) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg360 : ∀ k : Fin 1, 6871 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 6934 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (360+k.val)-6871) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 361) : 6871 ≤ seedRef (i) ∧ seedRef (i) < 6934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6871) := by
  have h := origin12Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6871 ≤ i) (hi : i < 6934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-6871) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6871+(i-6871)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-6871) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg361 : ∀ k : Fin 6, 6934 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 6977 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (361+k.val)-6934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 367) : 6934 ≤ seedRef (i) ∧ seedRef (i) < 6977 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-6934) := by
  have h := origin13Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6934 ≤ i) (hi : i < 6977) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) (i-6934) := by
  simpa only [show 6934+(i-6934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt13 (i-6934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6977, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs350 : i < 350
  · by_cases hs347 : i < 347
    · by_cases hs346 : i < 346
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs348 : i < 348
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs349 : i < 349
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
  · by_cases hs357 : i < 357
    · by_cases hs352 : i < 352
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
    · by_cases hs360 : i < 360
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs361 : i < 361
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
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State14]
  by_cases h : i<6977
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6977 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6977) hj
    change Sat f (wantedMask (i-6977))
    rw [q]
    exact outGood f good _ hj
