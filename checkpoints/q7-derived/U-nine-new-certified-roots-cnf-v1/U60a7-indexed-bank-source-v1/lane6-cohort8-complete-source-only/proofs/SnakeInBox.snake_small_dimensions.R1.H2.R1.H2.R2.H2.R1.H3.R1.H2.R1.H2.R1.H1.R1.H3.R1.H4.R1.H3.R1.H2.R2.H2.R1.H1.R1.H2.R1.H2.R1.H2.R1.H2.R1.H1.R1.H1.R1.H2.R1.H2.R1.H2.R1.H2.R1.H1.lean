import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x34280ae03380a404e004, 0x34800b603380a404e004, 0x6f5c5400650248050018005, 0xb401a005, 0x6f5c0a002d014808001c005, 0x26005, 0x37ae055024809003a005, 0x248014809c04a005, 0x1680a404a005, 0xa802500a803400a404c005, 0x66ec2500a803400e005a005, 0x32812408a005, 0x290068026812408c005, 0xdeb821808c02600b0038010007, 0x1b0b07303900a002f0148080018007, 0x7c01e007, 0x9c01e007, 0x26007, 0x1b807c02e007, 0x1780a404e007, 0x3380a404e007, 0x33812408e007, 0x6f5c09e0490178080018008, 0x1bd712c09200a004d014808001c008, 0x9402a00d006701b80a4032008, 0xdeb830015a0a803f81a008203801680a4040008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x33760a803400e004c008, 0x9402a00f206801a80b4052008, 0x15004a015006801e80e0052008, 0xcdd89202500a803c8194070008, 0x5200e206802c0124088008, 0x5200d006502b8134092008, 0x5200d006702a813c092008, 0x124052009, 0x9601b007803001680a804800c, 0xb403a00d, 0x5680b404a00d, 0x11a00d, 0x1780ac04e00f, 0x11e00f, 0x66381300920450218030012, 0x12a015, 0x492018, 0x1a9c06000e8042019, 0x9402a00d006501a80c0052019, 0x1c80dc052019, 0x2080e4052019, 0x96028004101f00f0052019, 0x308164092019, 0x3c8164092019, 0x1af4d4d85201fe0e106f81a0092019, 0x663c13801c, 0x663c13c01e, 0x68fc4900c005182000f2068030010406a020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x34260d006002e016e0a30400180082021, 0x184082021, 0x4c0218082021, 0x67a33760a80348124074022, 0x33760e00640180074022, 0x146023, 0x6f5c10207d0340194088024, 0x1a80b4052025, 0x3280b4052025, 0x1c80d4052025, 0x3280d4052025, 0x5680f405a025, 0x248060018007a025, 0x19408a025, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x1c80dc052027, 0x3380dc052027, 0x19c08e027, 0x66ec150028, 0x9402a00d004902080d405a029, 0x4a015007902480d405a029, 0x4a015006502480e005a029, 0x960062029, 0x1c80dc06a029, 0x2080e406e029, 0x6c2c14608003c816006e029, 0x1bd7d85828c1000790308124070029, 0x3c8104072029, 0xd6385201ac0d40518184092029, 0x960152029, 0x10006082e015a0a3050027408002c, 0x25808003f41820b8056828c14002c, 0xd0a679c15802c, 0x4ba02c, 0x1a3f07c83001700b705a828c130080030010406802d, 0x5c01e007f038819409202d, 0x36819409a02d, 0xa804c8258124013809802e, 0xa804c8258124033809802e, 0xd0a679c35c0be055029811c02e, 0x35c0be057828c13e02e, 0x68533ce1ae078833c14602e, 0xd0a679c15c02e, 0x22110e83fc1cc0e405c02dc15e02e, 0x342610007a03041700ad0518280080034, 0x7e83e41820b50518280080034, 0x7e83e41820b80518284080034, 0x11082f01700b605a8290128034, 0x3481a130da03f41f20b805902b4128034, 0x22105e02e016a0b20520270130034, 0x4420f805e02e016a0b0056828c130034, 0xd0986d01700ad0518274132034, 0x1b406a82e016a0b2056829013a034, 0x11083f81f20b805a82b4146034, 0xd0988841fc0f905c02b4146034, 0xd20684c168034, 0x4ca034, 0xd20684c16c036, 0x2f007903981a00b0038, 0x40810407a039, 0x172039, 0x6e4f376086040818408203a, 0xcdd832009003a, 0xcdd833009803a, 0xd4e66ec11603a, 0x6a6b37603a, 0x6a7348203a, 0x3b, 0x17e03f, 0x26412e09200c0040, 0x10007603041780b8056828c118040, 0x1b67d4e0284132040, 0xe004001fa0c105c02b4140040, 0x7002000c105f02e0140040, 0x1fe0f906082dc146040, 0x7002000c105f02f0170040, 0x66ec180040, 0x8003c41d80cd05e02e016e0b505782b414609d0460204098041, 0xd09830016e0a304001e00c0041, 0x1b6704081e40e4041, 0x36160e607202040f2041, 0x1b0b078028c102041, 0x6082f4172041, 0x6082fc172041, 0x960182041, 0x9704b01480340154092044, 0x14409a049, 0x14409e049, 0x4c825812402b80a2049, 0x3081640aa049, 0x3c81640aa049, 0x3081640ae049, 0x3c81840b2049, 0x4c825c06001e40b2049, 0xcf466ec162049, 0xa804c825812402b809c04c, 0xcdd83c819804c, 0xd646a6c19c04e, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x600218100058, 0x1b2059, 0x7803b810007e03841bc0d806a0280138060, 0x1b6711684001c20d806a8340146060, 0x2a012e03e4172060, 0x36160e607202040f2061, 0xd85828c0cc064, 0xe6065, 0xe6067, 0x1de06f, 0x7c02000f1077033415a070, 0x7c02000f107703b01a0070, 0x6d9c1e0070, 0x542070, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x2040fe077, 0x1b6708083c8182078, 0x6d9c1f0078, 0x1f2079, 0xd8583f414607e, 0x6f041fc07e, 0x202081, 0x32c0d604f026012e086, 0xcf466ec1e6086, 0x1b66d85e7a3376086, 0x9703580bc05682a814808c, 0x11e08d, 0x2b413a08d, 0x14208d, 0x33415a08d, 0x8b41bc0be050027c12c08e, 0x33c13e08f, 0x146093, 0x6c826412e095, 0x6a82d4132095, 0xdb03041700b7059029813e096, 0x6d81f20d705c02dc146096, 0x6d817c0b805b82c814c096, 0x6b827c132097, 0x6b82dc13e097, 0x7b835c16e097, 0x492098, 0x6d81fe0b805b828c13e099, 0x36c0c105b828c13e099, 0x304142099, 0x1f60db03f81f00be05c02dc146099, 0x36c0f906b82dc146099, 0xfd07c8364146099, 0x5c82d4152099, 0x6082e4152099, 0x7c82e4152099, 0x6082e416e099, 0x7c82e416e099, 0x110828c13c09c, 0x13e09d, 0x6b01fa0ec05802b414609d, 0x5e82d415a09d, 0x7e83841ba09d, 0x7f830417e09f, 0x7f837c19e09f, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x26407e83c41c20d505c02d415a0a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0x6d9f617a3f12c04041820a3, 0x1b0bcdd83841a20a3, 0x1ca0a3, 0x1ce0a3, 0x6d81ec0be05c02dc1640a6, 0x7a01e00e907303901900a8, 0x4b20a8, 0x6082e416a0a9, 0x7c82e416a0a9, 0x7c83041720a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x7e830417a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x7f82fc16e0af, 0x7883bc19e0af, 0x7f83c41de0af, 0x4ca0b4, 0x6082e416e0b5, 0x7c82e416e0b5, 0x7c83d41aa0b5, 0x7e83e41ea0b5, 0x7c83041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x8c02000fd07a03b01b80bc, 0x8c02000ff07b03b81bc0be, 0x1b6708083c81c20c1, 0x1f80fb03f41f20ed07403981b00d6, 0x5420f0, 0x1b6708083e41e40f1, 0xdb383f81f80f2, 0x37ae129, 0x37ae12d, 0x37ae141, 0x37ae149, 0x37ae171, 0x37ae179, 0x43a197, 0x4421ad, 0x4581ad, 0x4521af, 0x4581af, 0x4621af, 0x4421b5, 0x4621b5, 0x43a1b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421dd, 0x4521e9, 0x4381f1, 0x4401f1, 0x4601f1, 0x43a1f7, 0x4381f9, 0x4401f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x542259, 0x33cd9bb, 0x37259bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3580fd07882b414609d, 0x7f83e41e20b805b82bc14608e, 0xd8583e41720a9051818408202d, 0x36179bb060028c0c203801b80d4052020, 0x28c0d2029, 0x35eb9bb, 0x19bb12482e01500a3043010005a029, 0x3376087, 0x33760a304c006000c004, 0xcdd82a014609801c00d405a029, 0x33760c005682a014609804000e005a029, 0xcdd82e41500a304c80b4052008, 0x19bb06002e415209904001a005a029, 0x66ec4900e806002e016e0a8051820008203901a00b4052020, 0x33761c008002e01640ad0520248080034, 0x337625c1248300172080, 0x337625c06002e4100034, 0x66ec4c8248051826010006002080e006e03501780a4030008, 0x13289701820b9, 0xcdd828c13005002080a401c00c, 0xcdd82040e2041, 0x66ec4ba0f00340104070020, 0xdb387842000c105c02b4146040, 0x337610007c02b4080039, 0x33760c9, 0x33760a2, 0x33761f807c83a41800b805b82d4150080, 0x66ec2000f906a82640c0034, 0x19bb0db84001f20b805682640c0034, 0x66ec4900f906002e0150099]
def ts : List Step := [⟨0x66ec1f20a804c8194070019,39,0x538019810500420410057009f024c024802f0049005e014808500b9017404e8098812f00fc014c075001c0048041c095003f00f6052c020814c025804b803f8130026404e00278080⟩, ⟨0x33760c005b82000f0019,11,0xcc04580a1025604a009d007b029605300448080⟩, ⟨0x33760f906002e0150099,56,0x1c6053c05b008100a000e801900ee00bc007c09300ae028e01e805b815200ec02c002680a9014e054400e8031005c00b40a80089025204ac0940107021204a805c80ba027404c4097807e01d400fc020814c025804b803f8130026404e0012004f00f6052c05a0080⟩, ⟨0x337624907c82e0150099,41,0xa702a200600180076010e041802e005d027200b40958128020e04a801f804102980090027807b0296024407500b2017404c4097807e016802e409d012c025c01fc0980132027003380a98080⟩, ⟨0x33760f905c02d8150099,70,0x51804000b2032006180c001ba037006080d7013c01c0011806c0238044c04f81060234046007d806a01de029c0a0806900e80110021801b00ec04ac0940107021404a806100de01c400fc0208024009e01ec0a580ce00bc0524077012502a802c805a00b9029802440a980ea017404e8098812f00fc04b0097007f026004c809c0080⟩, ⟨0x19bb07c82e0150099,49,0x10301d2036409980d7019a03400920121022a0474087011b022e046408c00d1010a0418043815501dc04940aa00ce016402440a980b4017202e809d0131025e01f804d807b029604b0097007f026004c809c00e601ce05300750080⟩, ⟨0xcdd83f81700b705682a0132040,44,0x19e03d009081150000029c08b800a00a4021402e0106020e04a805c8084003a05280720089025a04ac09400ea017404e8098812f00fc0558012004f007e01ec0a58041029804b0097007f026004c809c0080⟩, ⟨0x66ec1700b705682a0132040,42,0xf007000b6035c06601150226045c08c008601fc055c083812a007e0104012004f00f6052c059815601080390044812d025604a00a600ea017404e8098812f00fc04b0097007f026004c809c0080⟩, ⟨0x19bb05c02b0150040,15,0x4e4092805d01dc04a0097007f026004c809c013a029803a80278080⟩, ⟨0x19bb05c02a0132040,52,0x18801b004f811801de02480a0807400bc01240230052014e013403b001c003a05600a5015901c80224083810a025404b40958128017404e8098812f00fc030806f00e201d400fc020814c025804b803f8130026404e0012004f00f6052c0ab0080⟩, ⟨0xcdd82e0150099,48,0x78000401d80a70090001c01000e5005a010001a00570142007000e808d00b002440ad00b302ac04ac0940107021204a805d013a026204bc03f00e601ce03a801f8041029804b0097007f026004c809c0024009e01ec0a58080⟩, ⟨0x19bb05402600f2041,17,0x13d011a0160098812f00fc0398073814c009e01780770125019602440750080⟩, ⟨0x33760b805b82a0082038,60,0x22c0404071803501ee03fc09d8081020c00500200039016a0000053807a016e011c00c81480014014809e801c003a04a40838109021404a805c803f00820530012004f00f6052c02f00ee024a032c04880ea007c02cc0ae015b017404e8098812f00fc04b0097007f026004c809c0080⟩, ⟨0x66ec4c81000788340150098038019c04e018,35,0x48008900ac01ec0198079006300f8003009d8067009c00500258128021404a8027803f00f6052c020814c025804b803f8130026404e00770125019603a80570080⟩, ⟨0x19bb0f803b81700b705782a0102041,44,0x26800a80830017012603cc04e80ac015604a805c8024009e01ec0770125019603a801f00b302b8056c05d012c025c01fc0980132027002dc0a3808e01ca010003d01290274052c020814c026204bc03f0080⟩, ⟨0x37afbc107883bc15e081034019c08c026,5,0xb1016c012807b80aa⟩, ⟨0xcdd82e016e0af05402040ce041,57,0xe301ea0454039811e023e057c0b0012b025003b8059815c016002a405d00b9002a04ec004815e01ca010003d012902740238098812f00fc02dc03a805000bc049406580ea015c051c01f8041025804b803f8130026404e0083812a02b60530018815d009e01ec0a58080⟩, ⟨0x66ec1700b705402040ce041,52,0x1c02540338161004e04ec00d000902bc04a007300e70048014c077003e00ea014001f812c025c01fc09801320270041c095007b00bc0494065815b01d400c40ae804f016e0238057014701ca010003d01290274052c020814c026204bc03f0080⟩, ⟨0x19bb15002b81500980328104078018,40,0xc2009404e0029002c0010001813b002602540338128021000f809d007500a00068022005e024a032c083812a007e01040a6012c025c01fc09801320270009003d814b00a603a80278080⟩, ⟨0xcdd8a801f20f107082e015a09804081a00ca0340168090030005,45,0x3601b60018080009f022803cc07e00e101e001b4057802c008400ac001000b00060014095007d017202e809d0131025e01f8096012e00f6052c06100e2029801d403a007f026004c809c012b025002dc0540080⟩, ⟨0xa804c8258124014409202e,3,0x1880498094⟩, ⟨0x33760b805b82a0102041,69,0x8a01b403c801b007c004c00a000b814602ca00ac0080013002204ec0b20163003401100538162015c01000470078028e01e805b812900fa0308012005301dc00f803a807400a000fc020814c020e04a803d814b00bc049406580ea025604a0059815c02b602e809d0131025e01f8096012e00fe04c00990138006205740278080⟩, ⟨0x19bb05c02dc150041,55,0x35c0648071018c0454089809f0140048809180960130053402f8140014205980ae812d01bc03880770091007c01d0028003f00820530083812a00f6052c027805e024a032c075012b025002cc0ae015b017404e8098812f00fc04b0097007f026004c809c0080⟩, ⟨0xcdd82e0150041,33,0xa7009a014800e805500ec059c0958128020e04a8098812f00fc00fc020814c025804b803f8130026404e0012004f00f6052c02f01250196056c0750080⟩, ⟨0xcdd82e0150038,55,0x1a0039006f0096000408b811801de0000053814100e80028029013c003a041c095009b01cc030806f00e201ce00fc0208024009e01ec0a5805e01dc0494065815b01c802240b4012d025604a00a600ea017404e8098812f00fc04b0097007f026004c809c0080⟩, ⟨0xcdd84001780b805b826008002e,25,0xca017003a00638065022a043408801170232022007a0067025004b803f8130026404e009d00df01c405300448080⟩, ⟨0x19bb07801fc0ca02d,18,0x3000ad021604a805d013a026204bc03f012c025c01fc0980132027001ec0a58080⟩, ⟨0x19bb05c02dc150065,58,0x6480c50140045406b8022022e046004e8085017a02fc05f008301e605ac085012a01be038801f80410048013c03d814b00bc02d40788106010e05280b480e4025a04ac094014c017404c4097807e017204e8096012e00fe04c00990138011205a007701250196056c0750080⟩, ⟨0xcdd82e016e0a8,48,0xd401ac03a00450034012c053816c02d403c40830087020e04a805c803f0082009003d814b00a6013c0a5016901dc0494065815b01c802240b4012d025604a00a600ea017404e8098812f00fc04b0097007f026004c809c0080⟩, ⟨0x66ec1700a8,61,0xd001e004801b80d8005601b800a8011023003bc09d80a7028201d0004004400a8013000d803000ec05b40b480e4011205a0077005e024a032c0ad8107025404b4095812800fa02e809d0131025e01f806100de01c403a801f8041029804b0097007f026004c809c0024009e01ec0a58080⟩, ⟨0xcdd830416e0a8,30,0x2f0051024a01d006580b301f2035407e812b0250041c09500ba027404c4097807e025804b803f8130026404e003d814b01d4013c0b70080⟩, ⟨0xcdd82dc150098,37,0x74008603e802f00b3024a0570065812b025002e809d0131025e01f8075001c00f205b80120107025400fc03d814b00820530096012e00fe04c00990138009e02240b78080⟩, ⟨0x66ec16e0a8,31,0x2340a101250166017806b013e02e002240b780ba027404c4097807e025804b803f8130026404e007300e7029803a8012004f00f6052c0b70080⟩, ⟨0x33760a8,45,0xb30068054401080cb005a02b8092812600bc012402900a7009a01d80b8801c003a01e40b70024007e013c075012b0250041c085012a017404e8098812f00fc04b0097007f026004c809c007b029601040a60080⟩, ⟨0xcdd82e4132029,30,0x2f009a027e028404680f8011202cc06900d301a802e809d0131025e01f8096012e00fe04c0099013800f6052c07300e702e404dc0a60080⟩, ⟨0xcdd89701800b903c8180082029,18,0xa18038025a04ac0940137019600f80b9813a011a039c098812f00fc03980a60080⟩, ⟨0xcdd82e40f205902080dc058029,53,0xbc00c802ec088810f0288029003a0090011e04080a280eb02e8023409580b9017404e809600e601bc037c07000e702e401e401200cb02e6017802e8128025c01fc0980132014400d004f809702700394020009900f6052c020814c026204bc03f0080⟩, ⟨0x66ec17207902c80dc058029,11,0x514041008902ea026403d814b019605cc02f0080⟩, ⟨0x33760b903c80dc058029,30,0xa2808201120298046005600ee05d8086012a017404e8098812f00fc04b0097007f026004c809c00e601ce01e409b814c019605cc02f0080⟩, ⟨0x19bb05c80dc058029,29,0x136007a01d004480a501d803b4059817700bc04ac09400ba027404c4097807e025804b803f8130026404e00a60079024e01680b90080⟩, ⟨0x33762a012e03e417202d,10,0x9a8089014a03b4098812f00fc05300b90080⟩, ⟨0x66ec54025c12402e410202d,22,0xa280820112029804680b302f202e809d0131025e01f8096012e00fe04c0099013801cc039c0a60080⟩]
def os : List (Nat × Nat) := [(337,0x66ec1f20a804c8194070019), (338,0x33760c005b82000f0019), (339,0x33760f906002e0150099), (340,0x337624907c82e0150099), (341,0x33760f905c02d8150099), (342,0x19bb07c82e0150099), (343,0xcdd83f81700b705682a0132040), (344,0x66ec1700b705682a0132040), (345,0x19bb05c02b0150040), (346,0x19bb05c02a0132040), (347,0xcdd82e0150099), (348,0x19bb05402600f2041), (349,0x33760b805b82a0082038), (350,0x66ec4c81000788340150098038019c04e018), (351,0x19bb0f803b81700b705782a0102041), (352,0x37afbc107883bc15e081034019c08c026), (353,0xcdd82e016e0af05402040ce041), (354,0x66ec1700b705402040ce041), (355,0x19bb15002b81500980328104078018), (356,0xcdd8a801f20f107082e015a09804081a00ca0340168090030005), (357,0xa804c8258124014409202e), (358,0x33760b805b82a0102041), (359,0x19bb05c02dc150041), (360,0xcdd82e0150041), (361,0xcdd82e0150038), (362,0xcdd84001780b805b826008002e), (363,0x19bb07801fc0ca02d), (364,0x19bb05c02dc150065), (365,0xcdd82e016e0a8), (366,0x66ec1700a8), (367,0xcdd830416e0a8), (368,0xcdd82dc150098), (369,0x66ec16e0a8), (370,0x33760a8), (371,0xcdd82e4132029), (372,0xcdd89701800b903c8180082029), (373,0xcdd82e40f205902080dc058029), (374,0x66ec17207902c80dc058029), (375,0x33760b903c80dc058029), (376,0x19bb05c80dc058029), (377,0x33762a012e03e417202d), (378,0x66ec54025c12402e410202d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 337 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x324186cc326182e49720b8a5be2bc94d89e44ec275126892648f24511e089c3761858c285c82ab14b8a344c22140f887b43b81ce0e206ec3721b00d786a83341920b2856825211b08c843c21410508203fc1f60b3057828812208104001d00b405902a812c02c015 else (if page<2 then 0x550aa79534a6352e2941484a21508276534499e4c9263d3189824bfa5f12e49684a3a5112848f447823b11cc8d645aa2d10f0870427210507682b4079fd8f567823bb9dc4ed87613af1cfce7a73b3991ba0d9a6cc3651b20d626af3531a74d3869834b9a3ccd8649 else 0x92348f246d22e91344021fd0d285c42c215b09c84cc2320e905f82e40e206d0277f13e89eb0f2f7843b25d26e8772e37f9bcadd06dd3491958c4361a3051816c09604301d804bfa5fbae5571cb875c32de16e4b6d5a52cf566cb315942c8162ab0257e2b91596aa2)) else (if page<4 then 0xa865416a074f8a79d39a9cb4e4a65531a9854c1a5bd2c695b4a6a52d2868f146ba3551828b74369fbcfda7eb3f49f8cfc27d33e89f14f8674b3a09c54df66f73749b2cd3e69d3449a1cd0267933b99d4cc665732a993cc4a60d2fe9714b865b92bd95a4a2e4eb25d else (if page<5 then 0xdc7ee37719b80dbfedc76dfb66ccb662330b8a1c4fe1af0d5869c3461970c9863c3161830bf85dc29e147097844c2060ff073832c1760b703d80abe75f36f997cabe4deeef6d7b5bd8dea6f517a7bd15e7eef976fbaddc0ede16bcb57d9e6ceb674b01d566a9553d else 0x1c6be34f1a38cfc62e2670cf85dc28e0d70577e9be7df06f7b767baa))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 51, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6264 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 307) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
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
theorem origin1Pg307 : ∀ k : Fin 2, 6264 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 6320 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (307+k.val)-6264) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 6264 ≤ seedRef (i) ∧ seedRef (i) < 6320 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6264) := by
  have h := origin1Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6264 ≤ i) (hi : i < 6320) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6264) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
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
  simpa only [show 6264+(i-6264)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6264) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg309 : ∀ k : Fin 3, 6532 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 6588 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (309+k.val)-6532) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 312) : 6532 ≤ seedRef (i) ∧ seedRef (i) < 6588 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6532) := by
  have h := origin6Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6532 ≤ i) (hi : i < 6588) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-6532) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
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
theorem origin14Pg312 : ∀ k : Fin 3, 6977 ≤ seedRef (312+k.val) ∧ seedRef (312+k.val) < 7031 ∧ seedMask (312+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (312+k.val)-6977) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 312 ≤ i) (hi : i < 315) : 6977 ≤ seedRef (i) ∧ seedRef (i) < 7031 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-6977) := by
  have h := origin14Pg312 ⟨i-312,by omega⟩
  rw [show 312+(i-312)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6977 ≤ i) (hi : i < 7031) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (i-6977) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 6977+(i-6977)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt14 (i-6977) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg315 : ∀ k : Fin 6, 7031 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 7086 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (315+k.val)-7031) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 321) : 7031 ≤ seedRef (i) ∧ seedRef (i) < 7086 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (i)-7031) := by
  have h := origin15Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7031 ≤ i) (hi : i < 7086) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (i-7031) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  simpa only [show 7031+(i-7031)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt15 (i-7031) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg321 : ∀ k : Fin 2, 7086 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 7135 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (321+k.val)-7086) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 323) : 7086 ≤ seedRef (i) ∧ seedRef (i) < 7135 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-7086) := by
  have h := origin16Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7086 ≤ i) (hi : i < 7135) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) (i-7086) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  simpa only [show 7086+(i-7086)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt16 (i-7086) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg323 : ∀ k : Fin 3, 7135 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 7187 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (323+k.val)-7135) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 326) : 7135 ≤ seedRef (i) ∧ seedRef (i) < 7187 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (i)-7135) := by
  have h := origin17Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7135 ≤ i) (hi : i < 7187) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh17) (i-7135) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  simpa only [show 7135+(i-7135)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt17 (i-7135) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Pg326 : ∀ k : Fin 5, 7187 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 7231 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh18) (seedRef (326+k.val)-7187) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 331) : 7187 ≤ seedRef (i) ∧ seedRef (i) < 7231 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh18) (seedRef (i)-7187) := by
  have h := origin18Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Lift (i : Nat) (hl : 7187 ≤ i) (hi : i < 7231) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh18) (i-7187) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited19 i (by omega)]
  simpa only [show 7187+(i-7187)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt18 (i-7187) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Pg331 : ∀ k : Fin 6, 7231 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 7276 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh19) (seedRef (331+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 337) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7276 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh19) (seedRef (i)-7231) := by
  have h := origin19Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7276) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh19) (i-7231) := by
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt19 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7276, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State19) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs315 : i < 315
  · by_cases hs309 : i < 309
    · by_cases hs307 : i < 307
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
    · by_cases hs312 : i < 312
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs323 : i < 323
    · by_cases hs321 : i < 321
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs326 : i < 326
      · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin17Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs331 : i < 331
        · obtain ⟨lo,hi,eq⟩ := origin18Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin18Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin19Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin19Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 42 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh20) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 42, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh20]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<42) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<42) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State20]
  by_cases h : i<7276
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7276 < 42 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7276) hj
    change Sat f (wantedMask (i-7276))
    rw [q]
    exact outGood f good _ hj
