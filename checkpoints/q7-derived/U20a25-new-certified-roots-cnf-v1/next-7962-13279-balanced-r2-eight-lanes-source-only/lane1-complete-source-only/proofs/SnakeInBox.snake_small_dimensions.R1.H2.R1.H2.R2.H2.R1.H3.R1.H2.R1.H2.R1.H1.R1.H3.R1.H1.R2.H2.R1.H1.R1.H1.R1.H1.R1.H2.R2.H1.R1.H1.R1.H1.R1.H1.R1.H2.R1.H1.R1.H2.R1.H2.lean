import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x82408802400a0030010005, 0x85408802400a0030010005, 0x69b022004101f80e804001f00d8044010005, 0xcd1046013005801c0080010005, 0x34012005, 0xc8044012005, 0x148044012005, 0x54012005, 0x148064012005, 0x37af9a204c01540700240100044018005, 0xe804401a005, 0x16804401a005, 0x26804401a005, 0x11401a005, 0x4400a0030010004401c005, 0x2300580208064022005, 0x23805c0208074022005, 0x4a007002f0148098022005, 0x4a00700300148098022005, 0x19d008c03841820a101c00dc022005, 0x26005, 0x8e018409a03c0100074028005, 0xdeb81f40ca03c01c00c8028005, 0x6402a005, 0x7402a005, 0x19a404e026002a005, 0x1b21cd104a41f00610148080032005, 0x2500300148098032005, 0x25006701800a4032005, 0xa404a005, 0x19404a005, 0x4a00d003801800a404c005, 0x65d8280110087030012004101e00e006002000f0030010006, 0x4400600200088038018008, 0x44008202f00f8044018008, 0x4400a00300100044018008, 0x46007002000c8058028008, 0x4600b00380100064028008, 0x19a208c0260070037010007c028008, 0xcd1046013005801c0080028008, 0x4a00700300148098048008, 0x4a00d00380148098048008, 0x4a00d003801800a4048008, 0x25007903280c0052008, 0x12580a4032009, 0x4700b803c010007402800c, 0x8240d803c01800b404800c, 0x11a00d, 0xfc05e00f, 0x1bc05e00f, 0x19a20608284038010, 0x19d0060828403c010, 0x65d8120010, 0x2080c4052011, 0x3880c4052011, 0xd1f00c4052011, 0x12505001c008003080ec052011, 0x1a6c02080e8062011, 0x1a400540104062011, 0x69b01f00c005b02600f006002c8120070011, 0x3881840a2011, 0x4cc24b07d01c40a2011, 0x43008003c81d00b405802a00e006e012, 0x22208003c81d00e40680308168070012, 0x7803901800b405902b0150090012, 0x32ec013, 0x8600e805c02c0154088014, 0x7a015, 0x12a015, 0x9b02d80ec03801b80c804c016, 0x1b807c032017, 0x2b80dc03e017, 0x1640ae017, 0x6688130018, 0xce80184042019, 0xd360300042019, 0xe4052019, 0xe406e019, 0x1e4072019, 0x3a81c00d80438180082019, 0xdd503e01e60ea06d01680b2019, 0x1af407981840b2019, 0x6f5c0f403e01e00ec06401a, 0x49601a, 0x92813601b, 0xce8092c03c01c, 0x668813801c, 0x92c03e01d, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x674013c01e, 0x30810404201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x3f81840be01f, 0x14003f81c408203c01c00dc060020, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0xa001f40c204101f00e0060020, 0x50018008002080f8060020, 0x3647a6cd1f03e41e60ea06c03001700a904e826c10e04101f00e8070020, 0xb0038010006102f01600a0020, 0x142021, 0x7a025, 0x9b02d80ec03e01c00dc064026, 0x1a40ce027, 0x14e027, 0x1a3e053821c05c028, 0x67f0150028, 0x69b0150028, 0x2080c405a029, 0x1a6c02080e8062029, 0x388104062029, 0x104072029, 0x1e4072029, 0xd3600e805c02c, 0x68f805c02c, 0x67f015802c, 0x1a6c06082f415c02c, 0x5e02d, 0x7602d, 0xd36010407a02e, 0x68f815c02e, 0x2080fc06e02f, 0x7602f, 0x5c010007103701a00a0030, 0x60810407a031, 0x60810407e031, 0x1a4005401c4082031, 0x608204082031, 0x162031, 0xec06e033, 0xea033, 0xd9169b84960d605b0158074036, 0xdb03d817c0b805b82c810e036, 0x4ce036, 0x104072037, 0x3f810407e037, 0x3f81dc0ce037, 0x3f81e40ee037, 0x5f82dc14e037, 0x99816e037, 0x5e010007903b01600aa038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x1e4082039, 0x1a6c06002e808003a, 0xd3668fc17403a, 0x690c17403a, 0xbf02000fe07d03b017807c03b, 0x3f81f40f603b, 0x674049603b, 0x33d603b, 0x1f408203d, 0x17a03d, 0x17e03f, 0xd360284132040, 0x494040, 0x36a1b21d7a05041f00f304001a00c2041, 0x4081c40c2041, 0x4081e40c2041, 0x4081e40e2041, 0x6f5b753b2107e03e0102041, 0x6082c4142041, 0x6082fc142041, 0x808304142041, 0x808304162041, 0x80830417a041, 0x92c182041, 0x1640aa045, 0x1a40ca045, 0x6a68190048, 0x6b1819804c, 0x6b1819c04e, 0x30817c0ae04f, 0x1ac606702400c2051, 0x35edac706b03500ac054, 0x1af406b03500ac054, 0x6bc81a8054, 0xae055, 0x1740b2055, 0x3e81840ba055, 0x363c056, 0x7081840ba059, 0x1af407981e40c2059, 0xd916bd41b405a, 0xd926bdc1b405a, 0x674049605b, 0x1ba05d, 0xd9103cc1c0060, 0x998494060, 0x4081e40e2061, 0x4081f40f2061, 0x36a1b2107303900cc064, 0x1b40d2065, 0x3c81c40d2065, 0x1e40ea065, 0x3c81c40d2067, 0x1dc0d2067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0xdbf6c841d40e906482a40e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0x36460f807501e00e406a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x34d806b, 0x6ea3642072, 0x6eab646072, 0x1e6073, 0xdd56c841f0078, 0xdd56df41f0078, 0x6dfc1f0078, 0x1f2079, 0xdd587f02000f307882f015a07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0x22507403601a00c905802a4110087, 0x29c112087, 0x6482a4112087, 0x11086401d40ba05b82c014e0a004e824411c087, 0x57827c11e087, 0x29c11e087, 0xd805f028013e09a04c8258122087, 0x29c12e087, 0x5782a414e087, 0x5b82a414e087, 0x5b82bc14e087, 0x31c14e087, 0x67832418e087, 0x6401a00a00488238118088, 0x64019a0b0050024411c088, 0x6401a00b0050024411c088, 0x1fe0f106482f81600af054829811c088, 0x10007c83cc1b00b8050026412c088, 0x3300d8050026412c088, 0x6a01d00b805802a4148088, 0x3500e805802a414c088, 0x10e83a81820be058828013e09d04b024411c08a, 0x11883a01920b0054829812408a, 0x8741e20ea05d02c415208a, 0x43a0ea06082f415c08a, 0x34d808b, 0x8901d80bc05802b414808c, 0x50827413608d, 0x2c415a08d, 0xce80284132091, 0x60828413a091, 0x708304142091, 0x19d0cd10384142091, 0x7882c415a091, 0x788304162091, 0x688334192091, 0x708344192091, 0x788344192091, 0x1e6093, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x274132095, 0x7d036017c0bc05d82e01640a004f8274132096, 0x60828413a099, 0x60828413e099, 0xce80384142099, 0x3e4172099, 0x49609a, 0x5e828413a09b, 0x6e828413a09b, 0x70830414209d, 0x4001f20f607a03601820be05e02e01600a0, 0xe004001820be05e02e01600a0, 0x2b41520a5, 0x2c415a0a5, 0x7a01f00f007483981c80a8, 0x7882c415a0a9, 0x7882c415e0a9, 0x69b01720a9, 0x7c83a41920a9, 0x68f815c0ac, 0x33d60ac, 0x2f41620ad, 0x1760ad, 0x7883b419a0ad, 0x7f02000fd07a03c41b80ad, 0xd3667f41740ae, 0x1e60b3, 0x4ce0b6, 0x3041720b7, 0x3e41720b7, 0x7e01f20f607a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x3e41820b9, 0x67404960bb, 0x7f02000fd07d03d01b80bc, 0x4940c0, 0x8083e41c20c1, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x7883841a20c9, 0x7c83c41d20c9, 0x1b60d5, 0x1e60d5, 0x1e60d7, 0x363c0da, 0x1e60db, 0x9984940e0, 0x1e60e5, 0x1e60e7, 0x6eab6460ea, 0x1e60eb, 0x34d80eb, 0x8083fc1fa0f1, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6c8b58e0f3, 0x6c935920f3, 0x6d3b6420f3, 0x40a10f, 0x422111, 0x42a111, 0x408119, 0x420119, 0x42a119, 0x37ae119, 0x41211d, 0x37ae11d, 0x410129, 0x41a129, 0x422129, 0x428129, 0x37ae129, 0x40a137, 0x408141, 0x410141, 0x418141, 0x420141, 0x428141, 0x432141, 0x37ae141, 0x42a161, 0x418171, 0x41a179, 0x37ae17f, 0x448191, 0x452191, 0x462191, 0x440199, 0x450199, 0x462199, 0x4401a9, 0x44a1a9, 0x4621b7, 0x4621c1, 0x4421c5, 0x4601c5, 0x4521c9, 0x4601c9, 0x4521e9, 0x4381f9, 0x4401f9, 0x4501f9, 0x4601f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4601fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x33a19bb, 0x34d99d1, 0x34019eb, 0x347d9fd, 0x3485a01, 0x34d9a41, 0x3755a6f, 0x358da9b, 0x363daf3, 0x364bb23, 0x3755b7f, 0x37adbab, 0x36400f3, 0xe407101e60e806c032418c088, 0xce808c41ec0da06c03001740b805b82c81520a604d8264120087, 0x19d01258104042011, 0xd3602e816c036, 0x69b04940f306c030417c0b00548298142099, 0xd3603cc1b00ba05802a4132036, 0x668823003700f8064022005, 0x1b5007981c40d2029, 0x69b01e6071028010407403001700a4040011, 0xd3609984960f30388104052011, 0x1a6c12584a41e60b903c0104070011, 0x1a6c0a0030010004101c00dc060020, 0x6f5b75214008083e41c20c002080e0060020, 0x6c8f4d810106081e00e4070, 0x69b02020f306081e00e0060, 0x674033014006c02e014009104382000c204101f00f0070030, 0x1b23d3609281f20f30708360150091030812007c03b, 0xdd5eb234d824a07c83cc1c20d805e02440c204801f00e0060020, 0x33a01980a003601820b8050024410e06102080e0060021, 0x34d80f8079830416209103c00e0052008, 0x1a6c07c03cc1500780388104070008, 0x1a6c12503e41e60e106c0324150091, 0x69b33f80f907983601800b804c825808203d01b80c0052020, 0x13380fc0600290100064010005, 0xd36099c4960f304c0104052020, 0x34d80f306c02980f0048, 0x8941e60e806c032418c088, 0xd36092c1e60d806082dc0f0048, 0x1a6c07983601820b705001e0090011]
def ts : List Step := [⟨0xd3603cc1b00c105b81e0090011,65,0x33031e0200008003a007c028806680c00266032800a8187011205b00b5016802e205c00b90129014e02a003481a3015c06040a180d6027806100ae81570290052c0c2815002a4054c015003c001005fc09f017b01a405000a08124028a061803680ec01c4007c000012600e802800d1007001d4038008381a0⟩, ⟨0x67402800c105082000c204101c00dc060010,5,0x6000b600d401a0178⟩, ⟨0x36fda6c13384001f20f306c032418c0c105f02e015c0a804b023811006102080dc04c010,51,0x3d802c005d00b600a00cf00190014012c08a819901e406940ab814b02a0054801080a20106033409980ca030e05b00b500f902d205940b8817002de05c8094817f027c03e80690140028200000700107028a061803a0070006c05dc0bc017b⟩, ⟨0xdeb69b04940f907983601820b7053812006e010,69,0xe40216058402e804b00b005900b1805e0098016c0cb006202ae0540010809c0118063804180db01ba03340980131025e02a805400a901be0698060019c015c06040a180d1027806100c2817f027c03480a1012400000514069818601aa01b407300ec01c403a0075812600e8028003800ea01c0041c01b017702f005ec048008f⟩, ⟨0x66882500f907b03d01b00b8050025811003801800a404c005,8,0x2ca05c807981280096032800e8021⟩, ⟨0x7c83cc1d00d80648318170088,8,0x30e05b00b5017102e004a00a00141⟩, ⟨0x34d80f907983601820b705001e0090037,74,0x30809800ba023407380c4009600600050009005603280d4805600a8026405700dc01bc06040c20143019c03340ca0195026004c40978114010c01e4039007100e602080408084010a06a009f00d201aa04e809d8140028205140c3006d01d8038807400eb003e00000930074014001c007500e0020e00d80bb817802f6023c0a9815f034e06900d101a0⟩, ⟨0x1a6c07c83cc1b00c105b81e0090037,28,0x4c0028024001b009600d407f80fe00d206a80a601a702f205e800000740140068803800ea01c0041c0d00036034805dc0bc017b⟩, ⟨0xd3603e41e60d806082dc0f0048,48,0xe406600cb8144013c04f00c180890286013007c81680302012c0b78172015c03c8094819c025c040409c80c1011406ac09f00fa0280050409200e201d003ac09300740140068803800ea01c0041c0d00036034805dc0bc017b⟩, ⟨0xd3603e01e60d806483181820a8050024411c08803c010404c008,22,0xb000f00342041806500cb005606680cd813e01a4035400f800001c0041c03a007002a6061406b0186⟩, ⟨0xd3603e01e60d806483181820a8050025812208e04401e0082026,23,0x3c008301030230061c0b7016c02c205a80b2016301e6012c00501ad02f005ec09d013b000003800838070⟩, ⟨0x69b01e60d806082dc0f0048,45,0x280114002809c801b009600d408000ff01fc01a40d700ae029806040c2814301ac033c0d60036034801d005001a2027c03480bc817a02ee05e00bd80d50000061803680e601d80388074007001d4038008381a0⟩, ⟨0x69b01f00f306c02dc0f0048,51,0x3c0081010602c003f806581a1009606380650036003a008400980ae02a606040c2814301a2035806780d8027c03480bb817801aa00000c3006d01cc03b0071007400e4025403800ea023a01f404b012b013404b40d7817b01d606800700107⟩, ⟨0x1b22d3606642380f306482e816e0b00538280122041,23,0x5c02d001a00b8030002c00af020a039007780f0027c05e00bd800001cc038807001070286058c0b08164⟩, ⟨0x6c8b4d819908e03cc1920ba05c02dc15a0a70500264122041,29,0x1700b4017006000af00b00414082010a008c03b808400fd022e047c0d8817802f60500092000001cc038807001070286058c0b08164⟩, ⟨0x34d80f907983601920c005b829c140099,49,0x8a032406400c480360364037c07980f202ee047404b00eb029a053c0ab81500278033409981a901d804f80690145030c06100c28153035001c803a0095013404ac096812700e003a807400e200da00000700107028205000bc017b⟩, ⟨0x69b01e60d805b82800f0048,75,0x3b80b1003102e4000809480ac0326041401b004200a206400250053033e0098014804d003200b802581b3019a04cc0d480ae030202f00a1813c0308055c0a5818502a005480a78153035004f8069004302ee05e009c014002820514069818601aa01b407300ec01c403a000f8000017c01d00390095025601c007500e0020e068004d012d035e05ec09381b0⟩, ⟨0x1a6c12583cc1b00a10488104052026,26,0x2980bc000a04f00a5818502a4054c00e802e00a2012c08080fe027c05e009c000001c0041c05f007400e402680bd8069⟩, ⟨0x34d80f306c02dc0f0048,53,0x6300fc06740cf808a0320033409981a9015c06040a1813c0308055c0c2815002a6005001b01b500d206d009381b000fa01c803a009602460254095809a025a06bc03800eb01d404f8069017702f005ec0000145030c01b407600e201d006800700107⟩, ⟨0x34d826612583cc1b00c906302200f004101c00a404c011,20,0x26606a406680d6030806140c881530028064009f00d2000003800838145030c00ec04d017b⟩, ⟨0x7c83cc1b00c906302e0152088,2,0x8e01a9⟩, ⟨0x3645a6c07983801b00780240104040011,49,0x17501b4068406680cc013a028806f806500c606480ad818501ac03600dc011d00fc03a408d806e00de06dc05701810180050c09f00d2028a061803680ec01c406800700107015600ec0be80960134022c0c5012b027204940bd81b6⟩, ⟨0xd3603cc1b00a104c81e0090011,40,0xb80160031806700fc01b8037801402b6054c0878185019e04f00dc808b02fa062804b003b015604ac04d01100272043804f813e01a405e00bd80d500000380083806d034004940db0069⟩, ⟨0x1bd7d63e9b04960f305b0260040011,31,0xbc03500b7001602cc006004a00ae0098014818d009e062805e812b017c04d409c01360032001c025817802f600000700107029805380c18143⟩, ⟨0xdebe6884cc24a0508064022005,11,0x4802c00ba0226004409c80c1025a02800a6014e⟩, ⟨0x1bd7d3603cc1b00a905081e0090011,37,0x15018000f402980bc019e06e001480ae009e06040c501bb025602f80de014c027c034806a813801d803880d00125036c01a400c8007009606e80bc017b00000380083811b⟩, ⟨0xd3603cc1b00a905081e0090011,16,0x15c06040dc014301ac04f00c281bd023604f80c300ec01c406800700107⟩, ⟨0x347c03b,3,0x1dc03d807f⟩, ⟨0x1b1e,6,0x5a80b60172060809a0137⟩, ⟨0x19eb,6,0x4b809b024004780bf017c⟩, ⟨0x1baad36092c2200f305b01c40ac030010006402e011,18,0x2b800c00900094044003f013404d80a1017b0300035006a8125000e00000700107⟩, ⟨0xdd569b01f20f3074832416c0a10148098032011,38,0x2c0012022602e80608139025a02800e1004a004c009c0a4014b029a00e00a9014f019a00ac09980ca027a05140c300d202f005ec0c20069024a0064003804e003e00000700107⟩, ⟨0xdd569b01e60d805081e0090011,34,0x4a81b702560268096812a0352070c02700700096049407600e200da06f80dd01b60340035c070010702f005ec06800d2027a05140c300ae0302050c06a00d5⟩, ⟨0x1baad36092c1e60790148080032011,28,0x18800b400f0151029400e4013809600a404ac04d00be027004e809d818602f603440c200d2027a036403a8008003200000700107⟩, ⟨0x1b5009403cc0f20300148064010005,6,0x62002d003c04e809d8186⟩, ⟨0xdd569b01e60a103c80a4032011,28,0x2a022806000c1029600700a901c6006e04b405001c5030c05e00bd80d401aa03440c200d2027a01a406c8075001000000700107⟩, ⟨0x33a024a0a002841320800308104070030,11,0x16c030005800ba0228086010d027204b40bc010e⟩, ⟨0x69b02520a104c82000c20380180044010005,16,0xae0170002006400cc02ac04d00550390055c0a4015002a405ec034809f⟩, ⟨0x6eab4d80f305081e4052011,30,0x62006c005a00b001501c9014600dc060009f021c012c0e38008003e01d409d013b030c05e00bd800001c0041c06a00d501a20610069013d⟩, ⟨0xd3609281e60d80548298142099,5,0x18b014c029c096809f⟩, ⟨0x6d435e9a6c07983000f2065030816808a0410180080022008,19,0x1f0019006400cc008c02080a1001e02b406a8186002c0000070010701b2025005180c7⟩, ⟨0x36a1af4d36092c1e607903a01a00c20410180080022008,21,0x5700b8001003200660082028406a8186002c0000070010701b202500518055017c02680bd80ab⟩, ⟨0xd36092c28008002080e0060020,8,0xbe015c03e005c00c801980bd80ab⟩, ⟨0x82408802400e8044010005,3,0x8006001a⟩, ⟨0x69b042a20908801b008804101d00c004801f0088030010005,5,0x3000ec01140120003⟩, ⟨0x6eab4d824b079828413207903280c0022008,62,0x7d81090242046408b00af00f0003800681d001f80444085005800ae073c0a3815902b005580e700cd018a03180e681cc02fa025805e00ab0256026805f0110027005000920145030c05e0068818401a404f40a18069023601c00e5009401460300087017b01a8035404f80200000038008380c7⟩, ⟨0x69b04940f306c02a4142099,8,0x1d404940e5813901c0041c087017b⟩, ⟨0xd3668f826c0ba053821c0ec04101c00c8050026,6,0x3f006b031401b80750070⟩, ⟨0x37adba9d3668f826c0f106482e816c0a9053021c0ec05702080e0064026,15,0x3c408d00e500ba037403e809e0092023003f006b008e06280bd80e3⟩, ⟨0xdeb6eab5e9a6cd1f05041e60e006c03241800ba04d82641200790338104050020,53,0x68016202c805800ed030e05b40b5818803a8074c05a0087019a024403600920190032409a8138026c0504092014501a605ec0a1811b01c601c00700107012802ec0aa015502bc055c0ae01590194028405180d901a20610069013d0180035006a8186⟩, ⟨0x1a6c10481b008203a01800b804800c,3,0xc003e0076⟩, ⟨0x37adbaad3603cc1b00a104c8240090030,83,0x5d0091013f01b602fc06e80b8008802380200166031803d008c811600f001e80eb00cd000c002404980ad018a03180e880c7004003100ea80ca02bc02840ad015702ac073809d013b028005140698186002c0000068818401a404f403480d90236038c057018102860380083809401460440055809f017602f005f01380180043806a00d502fa0258095809a03a401c00e501c4006c05dc0bc017b⟩, ⟨0x1bd6dd569b01e60d80508264120048,12,0x76075c04d01d2013e01c00e501c4006c05dc0bc017b⟩, ⟨0x7f02000fd079828413a09b,5,0x12c022404440a00142⟩, ⟨0x1976125850022010e04801040700300100074010005,7,0x8802e00590018000401b00ab⟩, ⟨0x37adbaad36092c1e60d80508240090041,60,0x1c203e00ba817303b201600ed01320180033006680a50146029006f81ce00760514069818601f403480c200e300e0072805701810286035006a8110013404ac0a30149028e05280ac814b004e014805f013801b204f4034801900a00710003804b03b000000700107006c05dc0bc017b⟩, ⟨0x37adb7ed3603cc1b00c905802a414209d04d82040f2061,20,0x1d8068407b817502ec076406d80cc0186030806f813d01a6061806a80fa01a4038c0700107⟩, ⟨0xdbf69b347c22508803cc1920bc05802a41280610180080022008,22,0x66003e01ea0094074800d023a01e008b010902ce04f40a00124030c0348000011b01c60380083817d⟩]
def os : List (Nat × Nat) := [(420,0xd3603cc1b00c105b81e0090011), (421,0x67402800c105082000c204101c00dc060010), (422,0x36fda6c13384001f20f306c032418c0c105f02e015c0a804b023811006102080dc04c010), (423,0xdeb69b04940f907983601820b7053812006e010), (424,0x66882500f907b03d01b00b8050025811003801800a404c005), (425,0x7c83cc1d00d80648318170088), (426,0x34d80f907983601820b705001e0090037), (427,0x1a6c07c83cc1b00c105b81e0090037), (428,0xd3603e41e60d806082dc0f0048), (429,0xd3603e01e60d806483181820a8050024411c08803c010404c008), (430,0xd3603e01e60d806483181820a8050025812208e04401e0082026), (431,0x69b01e60d806082dc0f0048), (432,0x69b01f00f306c02dc0f0048), (433,0x1b22d3606642380f306482e816e0b00538280122041), (434,0x6c8b4d819908e03cc1920ba05c02dc15a0a70500264122041), (435,0x34d80f907983601920c005b829c140099), (436,0x69b01e60d805b82800f0048), (437,0x1a6c12583cc1b00a10488104052026), (438,0x34d80f306c02dc0f0048), (439,0x34d826612583cc1b00c906302200f004101c00a404c011), (440,0x7c83cc1b00c906302e0152088), (441,0x3645a6c07983801b00780240104040011), (442,0xd3603cc1b00a104c81e0090011), (443,0x1bd7d63e9b04960f305b0260040011), (444,0xdebe6884cc24a0508064022005), (445,0x1bd7d3603cc1b00a905081e0090011), (446,0xd3603cc1b00a905081e0090011), (447,0x347c03b), (448,0x1b1e), (449,0x19eb), (450,0x1baad36092c2200f305b01c40ac030010006402e011), (451,0xdd569b01f20f3074832416c0a10148098032011), (452,0xdd569b01e60d805081e0090011), (453,0x1baad36092c1e60790148080032011), (454,0x1b5009403cc0f20300148064010005), (455,0xdd569b01e60a103c80a4032011), (456,0x33a024a0a002841320800308104070030), (457,0x69b02520a104c82000c20380180044010005), (458,0x6eab4d80f305081e4052011), (459,0xd3609281e60d80548298142099), (460,0x6d435e9a6c07983000f2065030816808a0410180080022008), (461,0x36a1af4d36092c1e607903a01a00c20410180080022008), (462,0xd36092c28008002080e0060020), (463,0x82408802400e8044010005), (464,0x69b042a20908801b008804101d00c004801f0088030010005), (465,0x6eab4d824b079828413207903280c0022008), (466,0x69b04940f306c02a4142099), (467,0xd3668f826c0ba053821c0ec04101c00c8050026), (468,0x37adba9d3668f826c0f106482e816c0a9053021c0ec05702080e0064026), (469,0xdeb6eab5e9a6cd1f05041e60e006c03241800ba04d82641200790338104050020), (470,0x1a6c10481b008203a01800b804800c), (471,0x37adbaad3603cc1b00a104c8240090030), (472,0x1bd6dd569b01e60d80508264120048), (473,0x7f02000fd079828413a09b), (474,0x1976125850022010e04801040700300100074010005), (475,0x37adbaad36092c1e60d80508240090041), (476,0x37adb7ed3603cc1b00c905802a414209d04d82040f2061), (477,0xdbf69b347c22508803cc1920bc05802a41280610180080022008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 420 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1730b945b22d61698b285922c81638aa452429013989c848a20f103070833c1930c8863c30c1840bf05d02ca1630af840c1ba0da06b831c1800b905602a41500a6050026012408b045020c10007303801980ca06402f814c0a4050027813808c03601600a4048022 else (if page<2 then 0x2ef9774bb25cf2db16b4b565aa2d0165cb045812bd95e8ada56c2b59504a5852628293ec9c04b925612989464a1250126c92247f23e11e88ec450226912c89244521490807de3e41ec0f5477e3ba1db8ed07603ad1ce0de86d63611a70cf867432a1810bc45de2ed else 0x46ca3211708b7451a27910486d433a1950c885242820fd0328113ef9e3ceca7623a39d14e8273d39e1ce4e6e7303949ca0e4e7183821bc4db66d43661b2cd7e6b835b1ad0d5269d34b1a40d1468133d19bccda65b32b194cc8263431918a0c3260c3059824c0c5fa)) else (if page<5 then (if page<4 then 0x5e42f156e4b685a8ad11664b29591ac795d8ae95722b8d5b0ad756aab39582aba55b2ac9562aa3540a9f54f6a76536a9b14baa2a509283d41ca0b50528153da9e94f427993949c44e1a68531c98d4c426153089814bf25ed2c69624a6a511286931488a439218904 else 0x7b2bd5dea2f4d7a0bcd9e38f067803bc9dcaee174839fdc80e3f71e38e1c6ae1370737f5bf4df66f1b789bbedd96cdb649b1cd886c1b605af4d646ae3535a90d4668b34459d0ce765ab26192ec9263cb1d58dec6c61fb0c1834c19607af8d7c4be05eeaf657a2bce) else (if page<6 then 0x8a5c52a2911478a3450a28314089f44ba25712a894c48a24111e88ec40a19d0cc86142fa1790b0850c28210107e83e41d60e707282bc0fe06501b7ed3f65fb0fd77eb3f55fa8fc77e03ef9f7afbc7ddbe99f42f997cbbe59f26f8a7c4be01edcf6c7b5bda1ecef66 else 0x99accc265532998acc4e61d2f6975cba65c52e096ecb625452a1942c9f64d125f92ec93a47b1ec8ebc74635d1a68ce466e2d31688af45662a3150))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4458 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4458 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4458 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4458 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4458 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4458 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 6, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 4458 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 390) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg390 : ∀ k : Fin 2, 4458 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 4515 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (390+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 392) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg392 : ∀ k : Fin 4, 4515 ≤ seedRef (392+k.val) ∧ seedRef (392+k.val) < 4582 ∧ seedMask (392+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (392+k.val)-4515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 392 ≤ i) (hi : i < 396) : 4515 ≤ seedRef (i) ∧ seedRef (i) < 4582 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4515) := by
  have h := origin2Pg392 ⟨i-392,by omega⟩
  rw [show 392+(i-392)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4515 ≤ i) (hi : i < 4582) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4515+(i-4515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg396 : ∀ k : Fin 1, 4582 ≤ seedRef (396+k.val) ∧ seedRef (396+k.val) < 4631 ∧ seedMask (396+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (396+k.val)-4582) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 396 ≤ i) (hi : i < 397) : 4582 ≤ seedRef (i) ∧ seedRef (i) < 4631 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4582) := by
  have h := origin3Pg396 ⟨i-396,by omega⟩
  rw [show 396+(i-396)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4582 ≤ i) (hi : i < 4631) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4582) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4582+(i-4582)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4582) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg397 : ∀ k : Fin 1, 4631 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 4684 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (397+k.val)-4631) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 398) : 4631 ≤ seedRef (i) ∧ seedRef (i) < 4684 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4631) := by
  have h := origin4Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4631 ≤ i) (hi : i < 4684) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4631) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4631+(i-4631)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4631) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg398 : ∀ k : Fin 5, 4684 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 4738 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (398+k.val)-4684) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 403) : 4684 ≤ seedRef (i) ∧ seedRef (i) < 4738 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4684) := by
  have h := origin5Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4684 ≤ i) (hi : i < 4738) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4684) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4684+(i-4684)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4684) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg403 : ∀ k : Fin 3, 4738 ≤ seedRef (403+k.val) ∧ seedRef (403+k.val) < 4809 ∧ seedMask (403+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (403+k.val)-4738) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 403 ≤ i) (hi : i < 406) : 4738 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4738) := by
  have h := origin6Pg403 ⟨i-403,by omega⟩
  rw [show 403+(i-403)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4738 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (i-4738) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4738+(i-4738)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt6 (i-4738) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg406 : ∀ k : Fin 7, 4809 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 4868 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (406+k.val)-4809) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 413) : 4809 ≤ seedRef (i) ∧ seedRef (i) < 4868 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-4809) := by
  have h := origin7Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4809 ≤ i) (hi : i < 4868) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-4809) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 4809+(i-4809)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-4809) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg413 : ∀ k : Fin 7, 4868 ≤ seedRef (413+k.val) ∧ seedRef (413+k.val) < 4918 ∧ seedMask (413+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (413+k.val)-4868) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 413 ≤ i) (hi : i < 420) : 4868 ≤ seedRef (i) ∧ seedRef (i) < 4918 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-4868) := by
  have h := origin8Pg413 ⟨i-413,by omega⟩
  rw [show 413+(i-413)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4868 ≤ i) (hi : i < 4918) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-4868) := by
  simpa only [show 4868+(i-4868)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-4868) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4918, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs397 : i < 397
  · by_cases hs392 : i < 392
    · by_cases hs390 : i < 390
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
    · by_cases hs396 : i < 396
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
  · by_cases hs403 : i < 403
    · by_cases hs398 : i < 398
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
    · by_cases hs406 : i < 406
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs413 : i < 413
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
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<58) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<58) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9]
  by_cases h : i<4918
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4918 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4918) hj
    change Sat f (wantedMask (i-4918))
    rw [q]
    exact outGood f good _ hj
