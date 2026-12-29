import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x22009002800c004, 0x22c00c004, 0x24c00c004, 0xd7a888400c004, 0x66e800c004, 0x10e004, 0x6798144004, 0xe005, 0xdeb89200ca05501a8030010005, 0x4a01500790148098010005, 0xa4012005, 0x6f5c49006502a8064018005, 0xb401a005, 0x1a806402a005, 0x9a02d008203501900b4032005, 0x1680a404a005, 0x96025006803280a404c005, 0xdeb81e40e206502480e405a005, 0xdeb81d00d8068032811005a005, 0x32813408a005, 0x32815408a005, 0xa4012007, 0xbc01e007, 0x37ae08103f807c032007, 0x1780a404e007, 0x1b80a404e007, 0x3380a404e007, 0x690337412805b02a014408601c00d405a007, 0x6f5c0c204f0178080018008, 0x8c026007002000c8058028008, 0x19ba08c02600aa038010006402c008, 0x9402a00d006701b80a4032008, 0x9402a00700300148098048008, 0x9402a00d00300148098048008, 0x4a01500380148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x33760a803400e004c008, 0x9402a00f206801a80b4052008, 0x9402a00f206803380dc052008, 0x9702500a803380dc052008, 0xd4e85201e20d10340160092008, 0xa4032009, 0x1a4052009, 0x66e8052009, 0xa80510124074009, 0xa2009, 0xa8051026010c009, 0xcdd026010c009, 0x112009, 0x337400b, 0x4b815c03e01780a804c00e, 0x67a415c03e01800a804c00e, 0x67a415c06e01f00c004c00e, 0xcdd0460130035014807c03200f, 0x3374013, 0xcdd046013008601c008002c014, 0x1a8074032015, 0x2a80d4032015, 0x99428008002080a4040015, 0xfc03e017, 0x4e00f004001c80d8068018, 0xcdd026010c018, 0x492018, 0x1800a20430088042019, 0xcdd0218042019, 0x4a015006801a80b4052019, 0x9402a00d006501a80c0052019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x66ec2500a803400d405a019, 0x68f82500b405401a005a019, 0x19ba0a0030010c08003f810406a019, 0x1bd7d4de6e815a0a304681f406a019, 0x308164092019, 0x3c8164092019, 0x5c8264112019, 0x5c8284132019, 0x1b407a03641780b805a8290132019, 0xcdd021803c01c, 0x2080f406a01d, 0x2080fc05e01f, 0x2080fc06e01f, 0x13e01f, 0xa0030008203e01a80b4052020, 0xa0030010007d02080d4052020, 0x50018004101f00f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0xcdd046013008602b8124070020, 0x4c0218082021, 0x142021, 0x68ff3760f807901e0074022, 0x1900c00430120080022, 0xcf466ec144022, 0x331c023, 0x35ea023, 0x4a015003801800a404c024, 0x8440e806c0340194088024, 0x1c80a404e025, 0x1a80b4052025, 0x3280b4052025, 0x5680b4056025, 0x5681b405a025, 0x14a025, 0x1b80bc052027, 0x3380bc052027, 0x3380dc052027, 0x1f80dc066027, 0x14e027, 0x66ec150028, 0x6798150028, 0x4a015007902480d405a029, 0x1a4062029, 0x960062029, 0x1c80dc06a029, 0x1b0bd2081a4092029, 0xd7a89602e00f004001c40a0029, 0x3881a40ca029, 0x1af507801a40cc029, 0x3881a40ce029, 0x348207203881a80d2029, 0x348207903901a80d2029, 0xd7a81e40d2029, 0x960152029, 0x67a415802c, 0x4ba02c, 0x1c00d704001820be05c02bc15a0a6047010005c02d, 0x21d0da02e016a0ad055821806802d, 0x2080f406a02d, 0x3881b40ca02d, 0x35c0ee05f02bc11602e, 0x6b817c0af055029811c02e, 0x684835c0be055029811c02e, 0x8741fe0b805b82bc14602e, 0x6b81dc0be05782a814c02e, 0x67a415c02e, 0x684815c02e, 0x3f81bc0ce02f, 0x3f81c40de02f, 0xb802000e206e03601a00a0030, 0xda03d01780b805a82c8148034, 0x6854168034, 0x4ca034, 0x66e82300980430160070035, 0x99016a035, 0xd20684c16c036, 0x685416c036, 0x68f816c036, 0x16e037, 0x608204082039, 0x4b82480700300082039, 0x3c81d40b2039, 0x9240b2039, 0x172039, 0x347e0c8060012008003a, 0x1a410e004001700b5056828008003a, 0x1a9cd1f830008003a, 0xcdd832009003a, 0x1a9cd1f832009003a, 0xcdd833009803a, 0x1ac7d2083580ac03a, 0x1a4107002180c003a, 0x6c2f483a3f08083040c003a, 0xd63e9073760f907482180e003a, 0x6a6b37603a, 0x6a6b47e03a, 0x6a7348203a, 0x3b, 0x17e03f, 0x1b670e003f01e40c105c027c0f0040, 0x1b670e004001e40c105c02b413e040, 0x36ce1c007903c41820b805782b4140040, 0x36ce0f907903a01b00c105b82d4140040, 0x7002000c105e02dc140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x13207002000c105f02e016a040, 0x7002000c105f02f0170040, 0x66ec180040, 0x35ea25d07e03200b2041, 0x1b0b05182040c2041, 0x1b6704081c80e2041, 0x1b0b05182040e2041, 0x1af506882040fa041, 0x1b0b078028c102041, 0xd7a8380102041, 0x960182041, 0x18a045, 0x348164092047, 0x1a40ce047, 0x18e047, 0x1a9c064028810c048, 0x6904190048, 0x6a68190048, 0x1a9d077839c0e004e, 0xe703b81bc0d0067831811c04e, 0x1af512c0404182050, 0x1c40c2051, 0xd7a6b1c1a8054, 0x6b241a8054, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x510218100058, 0xd6487e02000f907402e00c2059, 0xd7ae904190059, 0x1b2059, 0x2040fa05d, 0xf004001c20de06c0340140060, 0xd1f8380146060, 0xd858380146060, 0x6bd41c0060, 0x1b6715005c01e407203881b00d0061, 0xd7a82040e2061, 0xd7a83c0102061, 0xdebe6e84620e0068028011c061, 0x1af512c0404182061, 0x6bd40cc064, 0x6bd41c8064, 0xce065, 0x6bd41cc066, 0xa84102069, 0x1d2069, 0x36ce06b, 0x2040fe06f, 0x6e4f58e0e905482180f0070, 0x10007c83c41ce0d806482e0152070, 0xf804001fe0f10738340152070, 0x6d9c4c825812407c02000f2074034015a070, 0x35eba41d1f87c02000f9078834015a070, 0xd7a87c02000e8073838415a070, 0xd8589904b02480f804001f20f20788324160070, 0xd8589904b02480f804001e40f10740340160070, 0x6d9c162070, 0x1b6711603e41e40e806c0340170070, 0x7c02000f107703941a0070, 0x7c01fe0f9078839c1a0070, 0x7c02000f107703b01a0070, 0x6d9c1e0070, 0x542070, 0x1b6704081e40e4071, 0x66ec1a2071, 0xa801e2071, 0x35ea073, 0x1ea075, 0xd7a8404182078, 0x6d9c1f0078, 0x1f2079, 0xd85828c0fc07c, 0x6bd40fc07c, 0x6bd41fc07e, 0x6f041fc07e, 0x202081, 0x45a0d806802e01600a20500264110086, 0x4440c80540260112086, 0x14409e04e0248114086, 0x2210510248114086, 0x43a0ce057027811e086, 0x32c0d604f026012e086, 0x6798144086, 0x6082e0152086, 0x3e41e6086, 0x3724086, 0x2a4112087, 0x2bc11e087, 0x33c11e087, 0x1108278138087, 0x1140304142087, 0x67832418e087, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x7201d00d8068032418c088, 0x324132089, 0x2480d603c41ca0bc05a82b415408c, 0x11e08d, 0x2f413a08d, 0x14208f, 0x1a208f, 0x36c0be05c02dc14c093, 0x6d81ec0be05c02dc164096, 0x492098, 0x304142099, 0x6bd4142099, 0x7c82e4152099, 0x6082e416a099, 0x6082e416e099, 0x7c82e416e099, 0x7c8304172099, 0x7c8364172099, 0x7c8364192099, 0x7c83841b2099, 0x30414209d, 0x7e830417a09d, 0x30414209f, 0x6082fc16e09f, 0x12487001fa0f106082e016a0a0, 0x26412e030417a0a1, 0x3841820a1, 0x1a20a1, 0xcdd66341c20a1, 0x4580f207503981c80a2, 0x14e0a3, 0x1560a3, 0x6d81fe0f905f02e016e0a3, 0x33180a3, 0x35ea0a3, 0x13206d01e80bc05c02d41640a4, 0x1b60d903d81e40be05c02dc1680a6, 0x3c01580a8, 0x4b20a8, 0x7c82e416a0a9, 0x6082e416e0a9, 0x7c82e416e0a9, 0x7c83041720a9, 0x3900f106c032418c0a9, 0x4ba0ac, 0x6082f416a0ad, 0x4921c0080030416a0ad, 0x7e830417a0ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x7883bc1ce0af, 0x7f83c41de0af, 0x1820b1, 0x6c81680b3, 0x6c816c0b3, 0x4ca0b4, 0x6082e416e0b5, 0x7c82e416e0b5, 0x7c83041720b5, 0x7e830417a0b5, 0x7c83d41aa0b5, 0x7c83d41ca0b5, 0x2210fc04001f20e807283601700b7, 0x7c83041720b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7f83e41ee0b7, 0x4921c008003041780b8, 0xd7a87e02000f907403601aa0b8, 0x7e02000f907b03a01aa0b8, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x8b02000ff07b03b81bc0be, 0x3fc1ee0bf, 0x1b6708083c81e20c1, 0x3900e806c032418c0c4, 0x73835c1920c7, 0x3bc1ce0c7, 0x3c41a20c9, 0x7c83641ae0c9, 0xd7a83c41d20c9, 0xa844901f008003b81d00cd, 0x7f83c41de0cf, 0x3c41c20d1, 0x7f83841be0d7, 0x7f83e41ee0d7, 0x3fc1de0df, 0xd7a83e41e20e9, 0x1fe0eb, 0x5420f0, 0x1b6708083e41e40f1, 0xdb383f81f80f2, 0x1fe0f3, 0x35ea0f3, 0x6bd41fc0fc, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12f, 0x37ae135, 0x420139, 0x37ae141, 0x37ae149, 0x37ae171, 0x450197, 0x4421ad, 0x4401af, 0x4521af, 0x4421b3, 0x4501b3, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4501b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4621c1, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4381e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4401f9, 0x4441f9, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa844ba249, 0x9944b8258, 0xa804b8258, 0x542265, 0x337598f, 0x33cd9bb, 0x6bd75399bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x37adb67, 0x1b67d8588b42000d806a8340146060, 0x66e82800f0070030014606002080e005a020, 0xd4de6e82000e806c03401800ad05182600fc070030017008203f01c00d405a008, 0x358fa12cdd04001e20d8068030014607e02e010407e03801a80b4032015, 0x28c0d2029, 0x66e82800c0043020008203801b80d4052020, 0xdebe6e813008602300e006a026010005801c008, 0x33740f906002e416809804301a4070029, 0x37af9ba07c83601800b605a02a013208603480e0068029, 0x37afaf5cdd03e41800b605a02a014009904402180d203801a80b4052019]
def ts : List Step := [⟨0x1bd7cdd03e41800b605a02a014009904402180d203801a80b4052019,26,0x7006e0008015800d8094013e02a40d281a7036800800330073005606880d0010502e605d40bb804000c206700d780aa⟩, ⟨0x6f5f3740f906002e416808603480e0052019,31,0x6c004a009f015206940d380db00f401e006f80f1033402000da804e009e0100030819c0344068008281af026e05dc0d98122023a04800d900aa⟩, ⟨0x6d9f5ea0f907403401920b7051026410c070,8,0x1fe03b00918112023804800b780eb⟩, ⟨0x6bd41f20e806c02e015a08103f01c80cc041,10,0xca019102ae03a005c00fc017803780d400fe⟩, ⟨0x12c092025006901c00d4052026,7,0x1980400020032e01f8039802b⟩, ⟨0x37af9ba1328300130086040010406a029,12,0x78014401c00520076016802c805c02e405dc023003e⟩, ⟨0xdb3ea701f20d805c02a414408603801a40b2047,10,0xc500ec0278058006100bf0182038008380f0⟩, ⟨0x37af9ba07c82e415208603480e0052019,3,0x6d809d8138⟩, ⟨0x1bd7cdd030010c07f02080d4032015,11,0x5c025017700a200e4000000d006e00c8030819c⟩, ⟨0xdb3e6e81f209804301c00d203801a80a404c016,47,0x39405d005701f803ec0de8192013a0654072015501bc03280d381a5020c06ec0de00bf018004dc0d881b9023405cc0bb80d00124007801b005100720074020802c007c05c80d500e00344068008281af02d803c008380aa⟩, ⟨0x6a733740d8064030010c08103f012007e03801a80b4032015,18,0xb281ae01a803440d100bb016e03e805080c200be01840ce01a60348031007f00aa⟩, ⟨0xdebe6e84ba0c806002180b204801c00d4032015,17,0x17101f802d80d381a5037e016002c8083037a017c0bb80610338010404000d0⟩, ⟨0x35ea25d06401f80b2041,3,0x5c407e00b6⟩, ⟨0x68fb37412807c83001720b704c021807002d,8,0x9206c8038814a027400f80d001a2⟩, ⟨0x37afa3ecdd04001fe0f906c030017c098043018008203801b00b805a004,25,0xd20358045808b81680288021c044817d0306062c0988088038404c009780060116068004b01a2008200f80b98177⟩, ⟨0x37afb67cdd09741fe0c8060028c13008602080e006a015,61,0x103022004000b201440318063c0c580e302b403480d681ab01d60344025812d02cc059405d80b901f4034c09901080060015409e81a6019200e80b380cb034802a00e1805300a8014401c80ab00b003f802c808302ee0130040000d01a0016c02081c1037a03e002681c0007c02480b900aa⟩, ⟨0x1e108003fc1f20f10770340144070,8,0x25c03b4077016e02d406380c9018d⟩, ⟨0x4b80e00408104072029,4,0x7e02640230098⟩, ⟨0x6f5f47e23111407381dc0e006f034019e0870308138090040,8,0x21a036404e80a0021c031808580aa⟩, ⟨0x7e038010007f83e41d00d506082e0140040,3,0x56c0ab00b2⟩, ⟨0x36ce22d114088438010007e03e41e40d00678304152040,12,0x22a043c0588109021804340858106015804ec0a280f9⟩, ⟨0xd7ae8544ba22809403e41820b605400e0052007,19,0x53809a013e02960370048009100ce019803500220032051c04a817f0302020009e8015⟩, ⟨0x1af5cdd88a01f20bd05c02dc15a0a8043010005a008,45,0x1610140056003b00e000420410037811c023204d4059015302a201980b801460120050009f00ad02e6067c0d301a4014e05bc0d400f7016a03e40d181a100c004cc0310074026e01c00bd017f030606180ca80aa⟩, ⟨0xd7ae6ec4500f905e82dc15008602000e405a008,25,0x14c02da02400a88044016400fc0950197033204f40e5816f035003dc05a80f9034201800998062026e01c00c3009c⟩, ⟨0x6bd737622807c82dc15008602000e405a007,39,0x33805300cd011a038801a8018002c022807e80d502840544055812b016802c00e600150348029c0d480f7016a03e40d2819e03460684030013300c401d009b8070030c065404e00aa⟩, ⟨0x1820a20508248114086,3,0x4040928127⟩, ⟨0x6d9c38010007903041700b7051010000c004,11,0x498080816d0250054405900b1039c00080008005⟩, ⟨0xcf4896038010006080e4058029,8,0x120011009f803f032e01fc04001a1⟩, ⟨0x35eb9bb11407002000f905b8100072007,12,0x39a0740030013300c404dc038010602a002d40028007⟩, ⟨0x6bd73762280e004001f20b7056810005a007,25,0x680068008800c00160114050805580b4039605cc0cf80600266018803a0137002a01c00830150016a001400381d1⟩, ⟨0x35eb9bb11407002000f905b810005a007,29,0xdb00ce0068012002500f603c40cd013d03a405cc0cf80f501c206a00d181a100c004cc0310137002a01c00830150016a001400381d1⟩, ⟨0x35eb9e912c07002000c105c02dc08002c,10,0xa881700164050008d81540234065c03f8080⟩, ⟨0x19e90e006b82000c105f02e015a04001680a404e007,6,0x40808a003001bc08b00b2⟩, ⟨0x35eb9bb0e004001f20bd05b82b4080007,40,0x1cc01ec070002103aa046808e012c016405440330170012005200a0013e02e6067c0b780f501c206a00d181a100e80054038017d0324074c0ea0137020c0014003815000c004cc03100b5⟩, ⟨0x1af5cdd87002000f905b82b4080007,43,0x39c03c8021011a023003400350066006000b008a01fa05080a880ab025802d005801d602e605d00cf81a2034006740d481a3034201d000a80700324074c0ea0137020c0014003815000c004cc03100b5⟩, ⟨0xd7ae6ec38010007c82dc080007,35,0x5b40a60151012002c8021011b00f6055008d003f01e2065c0cd013d03ae07500380137020c054005a8173033e05bc07a80e10350068c0d08060026601880028007⟩, ⟨0x1af5cdd87002000b7054010005a007,39,0x4f40340197004205500198018002c0530045016d0284054405580b3029202400488026016a05cc0ba019f02de01d009b807c03460684030013300c403e00ec00e1035003d400a8070⟩, ⟨0xd7ae6ec38010005b82a0080007,11,0x46808f819703a802000ec8137016a01800998062⟩, ⟨0x6082dc152086,2,0x830139⟩, ⟨0x35eb9bb12e02a006a007,24,0x34036c0128043008805cc0cf8074002a00fc0cb807b01e2066809b80f503460684030013300c401c007081a8⟩, ⟨0x35eb9e90e083c417c0b805b80a404e007,17,0x850286040804500de0230006000d006f02660014003818502fa06180c10184⟩, ⟨0x35eb9bb12483c416e0b504301c4080039,26,0x9200af014805a406b805e019a011c04d81a2034006740b781a803460684030013300c401c00ed803f0236046805a80aa⟩, ⟨0xd7ae6ec4b81c105c02dc080007,28,0x28402280ee8018004a077804801dc00f605ac0788197033403d407081a803460684030013300c404dc00a807003b6001400380b5⟩, ⟨0x35eb9e912406b83580f106082dc16a0ad055019c052027,10,0x8a00860284044c04500dc00d8037409f006f⟩, ⟨0x67a435c0be055029811c02e,2,0x43008a⟩, ⟨0xd7ae6ec4901f808003c41ce0b805b82d40ca0390148064018005,17,0x15902a405a40a6805e0194011c005819f034406800ce816f00c406940cf00aa⟩, ⟨0x1af5cdd87e01e20e705c02dc0f006c034019408003901a0090030005,23,0x19000a00f6019405640ab017602a405a401e805e034406800ce8062034a06780ae00b502de06a004b80aa⟩, ⟨0x1af5cdd8a844ba1c105b82d410c04001c80a404e006,56,0x2c6057c051015d002602f800901620134034005000cd002203c80f181e20108037806d81e0001802080cb019202fa0624001818002f6061c0c20186030a067c03d80f101ea068c0d0806002660188070815c02d605bc0d40080027a0660049819b029202d403280aa⟩, ⟨0x35eb9bb15089743800b705a82a0080027,40,0x108036c047006c011a032006b808a01fa03540a10151025602cc04f0179033e06a403a0137033601ec07880f503460684030013300c401c0070815c02d605bc0d40080027a052405a80aa⟩, ⟨0xd7a84001820b805b8100052009,8,0x30a073c001800a002a04cc0b781a8⟩, ⟨0xd7ae6ec5421c106082e016e0b50540098010006,44,0xa0046801f814f029c05a409f019700bc037003f8080001200400078196000606000c38185034406800ce815c02d605bc035002102e6067c03a013700f603c407a81a303420180099806201c206a003800aa⟩, ⟨0x35eb9bb0f804001600a801b8098048008,33,0xe9012200fc07800a000bc01d4022807b00ec01f4011002302e6067c0d101a0033a06980d200a702de03d407081a803460684030013300c404dc03800aa⟩, ⟨0xd7ae90444212807283041700b605a82a014806701b80d0052004,16,0xf8009c07c014e011e04f809e8028002a051c001818002fc03d407081a8⟩, ⟨0x35eb9bb13207c03800c105a82b4150069,28,0x1d204fc07800a000bc03dc03d807600fa06880d0019d034c0690053816f01ea03840d401a3034201800998062026e01c00a280aa⟩, ⟨0xd7ae6ec4c825812407c02000f906802b410c070,12,0x1cc02980d200a702de06a00d181a100c004cc03100aa⟩, ⟨0xd7ae6ec4c81f80f807001820b805a82b4150086036019c06e008,37,0xce02d203340b580d701ac07ac06a812b0258027802f00f7007e009c00f817302f2067c0d101a0033a05bc0d400f5034a06780d181a100c004cc0310070017a04dc0f500aa⟩, ⟨0x1af5cdd87e03e01c006082e016a0ad05400dc05a025,22,0x4f011b018e00bc01701ec00d2068c0d080600266018805e8137000a003c048806601b6019c03800aa⟩, ⟨0x1af5cdd83041700b605a82a005a025,26,0x15003f0050065c09e81ed032606400c281e901b603700338066001e01a80b9819f034604dc0380095034201800998062⟩, ⟨0x35eb9bb0e003041580a8,37,0x2303dc02540a88170025202cc08f009002360108015007b023400fc078815c032e06640cd007f026c04f40b9819f02de03d407081a803460684030013300c401c005e8137⟩, ⟨0x6bd73761f006082b40d2029,25,0x16001ce03c0050005e01ee01ec03b007d034406800ce81a60348029c0b780f501c206a00d181a100c004cc03100aa⟩, ⟨0x35eba4112c07001820b805a82b4052009,12,0x39c027800280020002031c0050015005c04cc05e80aa⟩, ⟨0x6bd44b82580e0030416a0ad,7,0x57009f816b032e06680b781a8⟩, ⟨0x1af5cdd89602020c1,14,0x6d00a5034406800ce81a60348029c0d181a100c004cc03100aa⟩, ⟨0x6bd73762a112e870016a0a80340100048008,13,0x1e5012a00840118173033e0684030013300c401d009b8070⟩, ⟨0x1af5d2087001820b505682a0052009,7,0xbc08f000503e200280998137⟩, ⟨0x1af5cdd88801e20c105a82a00c2024,47,0x31406f00ef003801b00a0808a02da00300a1015100ba04b00e780b40160076804e009501e80090010802303e805cc0cf816f0350067803a00bd03e607c00c8013e010007c809b81f503de061403801a3034201800998062⟩, ⟨0xd7ae6ec3800c105c02d4150025,14,0xe781da03dc04cc0b781a8017a07cc007808003e407bc09b8070⟩, ⟨0x6bd737622006082d4150025,22,0x368095004a052404e01f701b6019c0f80190010007c809b81f503de061403801a3034201800998062⟩, ⟨0x35ea2580b803c00c2029,5,0xc800ee036007801a8⟩, ⟨0x6bd737622006082d4150061,7,0x7d80fc01f900e004dc0bc819f⟩, ⟨0x19e90e006b82000c105c02dc15a0a6043810005c02d,4,0x2840204085008a⟩, ⟨0xd7ae6ec49022006082e016e0a8040018405a024,48,0x2ac03280a9000801bc036c03601fb019a03380b4800c00bc01bc0e78026004207680f30173034406800ce816f035006940cf0074017a07cc0be019303e007bc0c2819003f201c009b8179033e02400fd01a100c004cc03100aa⟩, ⟨0xdb3e7a438012807903c41820b805682a014406801b80d4052024,15,0x2b804501ce00d60014001000100c6002800a8075004601d005e8137⟩, ⟨0x1af5cdd88801820b805402000c2024,26,0x1f804803f8075004a81fd02e605bc0d400bd03e607c00f78185032007e4038013702f2067c04801fa034201800998062⟩, ⟨0xd7ae6ec4400c105401c40c2024,46,0xaf00de014601b40660111012a03e0068011f024203340178162000a0280005002d00620090031809c03fc035c07981730348029c0d401a303420180099806200e806200f801ef030a06400fc8070026e05e40cf80aa⟩, ⟨0x6c2f5ea26412c09203e01000788324160070,4,0x1d405800b1016f⟩, ⟨0x6bd737622006082a00e0061,43,0x39c02f002900e400b406780c3040000fc0240080033403c40b98178034406800ce81a60348029c0b7819e034605140f981f003de06140c801f900e004dc0bc819f029002400fd01a100c004cc03100aa⟩]
def os : List (Nat × Nat) := [(437,0x1bd7cdd03e41800b605a02a014009904402180d203801a80b4052019), (438,0x6f5f3740f906002e416808603480e0052019), (439,0x6d9f5ea0f907403401920b7051026410c070), (440,0x6bd41f20e806c02e015a08103f01c80cc041), (441,0x12c092025006901c00d4052026), (442,0x37af9ba1328300130086040010406a029), (443,0xdb3ea701f20d805c02a414408603801a40b2047), (444,0x37af9ba07c82e415208603480e0052019), (445,0x1bd7cdd030010c07f02080d4032015), (446,0xdb3e6e81f209804301c00d203801a80a404c016), (447,0x6a733740d8064030010c08103f012007e03801a80b4032015), (448,0xdebe6e84ba0c806002180b204801c00d4032015), (449,0x35ea25d06401f80b2041), (450,0x68fb37412807c83001720b704c021807002d), (451,0x37afa3ecdd04001fe0f906c030017c098043018008203801b00b805a004), (452,0x37afb67cdd09741fe0c8060028c13008602080e006a015), (453,0x1e108003fc1f20f10770340144070), (454,0x4b80e00408104072029), (455,0x6f5f47e23111407381dc0e006f034019e0870308138090040), (456,0x7e038010007f83e41d00d506082e0140040), (457,0x36ce22d114088438010007e03e41e40d00678304152040), (458,0xd7ae8544ba22809403e41820b605400e0052007), (459,0x1af5cdd88a01f20bd05c02dc15a0a8043010005a008), (460,0xd7ae6ec4500f905e82dc15008602000e405a008), (461,0x6bd737622807c82dc15008602000e405a007), (462,0x1820a20508248114086), (463,0x6d9c38010007903041700b7051010000c004), (464,0xcf4896038010006080e4058029), (465,0x35eb9bb11407002000f905b8100072007), (466,0x6bd73762280e004001f20b7056810005a007), (467,0x35eb9bb11407002000f905b810005a007), (468,0x35eb9e912c07002000c105c02dc08002c), (469,0x19e90e006b82000c105f02e015a04001680a404e007), (470,0x35eb9bb0e004001f20bd05b82b4080007), (471,0x1af5cdd87002000f905b82b4080007), (472,0xd7ae6ec38010007c82dc080007), (473,0x1af5cdd87002000b7054010005a007), (474,0xd7ae6ec38010005b82a0080007), (475,0x6082dc152086), (476,0x35eb9bb12e02a006a007), (477,0x35eb9e90e083c417c0b805b80a404e007), (478,0x35eb9bb12483c416e0b504301c4080039), (479,0xd7ae6ec4b81c105c02dc080007), (480,0x35eb9e912406b83580f106082dc16a0ad055019c052027), (481,0x67a435c0be055029811c02e), (482,0xd7ae6ec4901f808003c41ce0b805b82d40ca0390148064018005), (483,0x1af5cdd87e01e20e705c02dc0f006c034019408003901a0090030005), (484,0x1af5cdd8a844ba1c105b82d410c04001c80a404e006), (485,0x35eb9bb15089743800b705a82a0080027), (486,0xd7a84001820b805b8100052009), (487,0xd7ae6ec5421c106082e016e0b50540098010006), (488,0x35eb9bb0f804001600a801b8098048008), (489,0xd7ae90444212807283041700b605a82a014806701b80d0052004), (490,0x35eb9bb13207c03800c105a82b4150069), (491,0xd7ae6ec4c825812407c02000f906802b410c070), (492,0xd7ae6ec4c81f80f807001820b805a82b4150086036019c06e008), (493,0x1af5cdd87e03e01c006082e016a0ad05400dc05a025), (494,0x1af5cdd83041700b605a82a005a025), (495,0x35eb9bb0e003041580a8), (496,0x6bd73761f006082b40d2029), (497,0x35eba4112c07001820b805a82b4052009), (498,0x6bd44b82580e0030416a0ad), (499,0x1af5cdd89602020c1), (500,0x6bd73762a112e870016a0a80340100048008), (501,0x1af5d2087001820b505682a0052009), (502,0x1af5cdd88801e20c105a82a00c2024), (503,0xd7ae6ec3800c105c02d4150025), (504,0x6bd737622006082d4150025), (505,0x35ea2580b803c00c2029), (506,0x6bd737622006082d4150061), (507,0x19e90e006b82000c105c02dc15a0a6043810005c02d), (508,0xd7ae6ec49022006082e016e0a8040018405a024), (509,0xdb3e7a438012807903c41820b805682a014406801b80d4052024), (510,0x1af5cdd88801820b805402000c2024), (511,0xd7ae6ec4400c105401c40c2024), (512,0x6c2f5ea26412c09203e01000788324160070), (513,0x6bd737622006082a00e0061)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 437 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2270fb078a39c1af8d5069e3141898b685802ba15c0900448221110087043421710a88304021c30e106ec3721b00d786ac3541a80c906082d415b092046c23411908a04181fa0b2058829414609004081c00ca055028012008002e010808003c00a004801c00c001 else (if page<2 then 0x41e1fd8fc67d83eb1f48fa27ce3e29ed8ec275e3ad9cf4e667323769b8cd9a6ca3649ad4d4e6a234c1a5cd2268b33a19ccce465f3271934c6261b2e89734b925c52d31684b3e58d2c49530a4451c28c94409d84ea25c12c89504a524a924c91e48c2451224900474 else 0x5e62f0971cb7e5bc2dd16c6b5f5aa2d2566cb315982c8163cb1a58c2c45612aec565aa89542a9f54f2a2d4daa6c534a98d4baa5c5272931486a4251ba8d1462a2a4f9276d3b49d94e6a6a134499f4cca48121290847923c51da8e946ba34d19e893429213d084841)) else (if page<5 then (if page<4 then 0x85d42e21610ae853427a139099846c1ca0d505a82940e6071036813c0720370027febfd9fdefe87f3bf95fb6fd67d43e81f20f777babd15e48f20788bb85db6ed77623abdd46e897443a0dc10dfe6feb7cdbc8dd56e836edb74d756b5345d9eabf55fa2fc17b8bd9 else 0xa53d296943482a3c51ca8e346ba30516686f4079ff4fee7e33e89f14f727993c49dfcef675739c9ca4e0a6ed3639aecd526a734f9a74d2e689336998cc9e5db28c941c9de46f22e91547ee3d71b38d946522e71678a144fa23b10187ec3a61c70d2866c3121850be) else (if page<6 then 0xbd6deaef4f7a5bcfddfeeb7703b785b6eda16c3b57da72d13686b3fd9f6cf3675b3a59a6cb361cb05d822bd55e3aead6f6b675aead0564aacf55faa6d526a53526a8f5462a2d50da865426a0b503a8053da9e74f1a77539a9cb4e4a6dd3629a94caa64530696f4ad else 0x19bbcdae6cb353997ccb658b2c3903c6d61db0df86ec35e1ab0d3868c32e1930c7862c30617b0bb85cc2a61470a184ec25e113085841c2060c305f82ec0d6067031817c0adf7efbd7dcbe75f32f957c9bdcdedaf677b1))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 43, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6264 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 427) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg427 : ∀ k : Fin 1, 6320 ≤ seedRef (427+k.val) ∧ seedRef (427+k.val) < 6379 ∧ seedMask (427+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (427+k.val)-6320) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 427 ≤ i) (hi : i < 428) : 6320 ≤ seedRef (i) ∧ seedRef (i) < 6379 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6320) := by
  have h := origin2Pg427 ⟨i-427,by omega⟩
  rw [show 427+(i-427)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6320 ≤ i) (hi : i < 6379) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6320) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6320+(i-6320)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6320) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg428 : ∀ k : Fin 1, 6379 ≤ seedRef (428+k.val) ∧ seedRef (428+k.val) < 6440 ∧ seedMask (428+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (428+k.val)-6379) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 428 ≤ i) (hi : i < 429) : 6379 ≤ seedRef (i) ∧ seedRef (i) < 6440 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6379) := by
  have h := origin3Pg428 ⟨i-428,by omega⟩
  rw [show 428+(i-428)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6379 ≤ i) (hi : i < 6440) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6379) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6379+(i-6379)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6379) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg429 : ∀ k : Fin 2, 6487 ≤ seedRef (429+k.val) ∧ seedRef (429+k.val) < 6532 ∧ seedMask (429+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (429+k.val)-6487) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 429 ≤ i) (hi : i < 431) : 6487 ≤ seedRef (i) ∧ seedRef (i) < 6532 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6487) := by
  have h := origin5Pg429 ⟨i-429,by omega⟩
  rw [show 429+(i-429)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6487 ≤ i) (hi : i < 6532) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-6487) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 6487+(i-6487)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt5 (i-6487) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg431 : ∀ k : Fin 6, 6532 ≤ seedRef (431+k.val) ∧ seedRef (431+k.val) < 6588 ∧ seedMask (431+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (431+k.val)-6532) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 431 ≤ i) (hi : i < 437) : 6532 ≤ seedRef (i) ∧ seedRef (i) < 6588 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6532) := by
  have h := origin6Pg431 ⟨i-431,by omega⟩
  rw [show 431+(i-431)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6532 ≤ i) (hi : i < 6588) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-6532) := by
  simpa only [show 6532+(i-6532)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-6532) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6588, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs428 : i < 428
  · by_cases hs427 : i < 427
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs429 : i < 429
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs431 : i < 431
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 77 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 13, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<77) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<77) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State7]
  by_cases h : i<6588
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6588 < 77 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6588) hj
    change Sat f (wantedMask (i-6588))
    rw [q]
    exact outGood f good _ hj
