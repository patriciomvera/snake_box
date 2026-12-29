import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x9002800c004, 0x49802800c004, 0xeb02d015000c004, 0x10e004, 0x6f5c08802400a0030010005, 0x36460eb05400d406002900c8030010005, 0x36460eb05400e006a0300148030010005, 0x127046005202000c8058010005, 0xc8044012005, 0x33d00a804c0044012005, 0xcdd02601240900148048012005, 0x54012005, 0x94012005, 0x114012005, 0x8801400920410180044014005, 0x4401a005, 0x9401a005, 0x13401a005, 0x4400a00300148080022005, 0x19e808802a01300500180080022005, 0x22005002080a4022005, 0x26005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0xd402a005, 0x9402a00d003501800a4032005, 0x1a80a404a005, 0x148044012007, 0xf804401e007, 0x5c01e007, 0x9c01e007, 0x4400a004f01800a4022007, 0x26007, 0xf806402e007, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x220050018004401c008, 0x22006102680c0022008, 0x46007002000c8058028008, 0xcdc04601300380100058028008, 0x46006e035010007c032008, 0x9402a00700300148098048008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0x148064022009, 0x1d60c8054024010e009, 0x112009, 0x1d600b, 0x4400a0030010004401c00c, 0x1bd713203ac19c06102f817004001f00a004401e00c, 0x6f5c0b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0x6f5c0b803b010007c02800c, 0xdeb81840b603c010007c02800c, 0x6f5c0c205b01d808002800c, 0xa603300b8050026812808800c, 0x2a00d, 0x7a00d, 0xba00d, 0x11a00d, 0x27807c02200f, 0x2f807c03600f, 0xc405e00f, 0x11e00f, 0xcbb0240114010, 0xcbb0248120010, 0x6f5f5939b813204001d60e006c03041700b1050026411008704001840be05001a8080028011, 0x184042011, 0x1880b4052011, 0x1880bc052011, 0x2080c4052011, 0x3880c4052011, 0x2080c405a011, 0x2080c405e011, 0x388104062011, 0xcbb6524124012, 0xb6013, 0x6c93592013, 0x9a01d007803801a80c8048014, 0x9a02d007803801a80c8048014, 0x9a02d00e803c01c00d4048014, 0xd4032015, 0x1b807c032017, 0x12e017, 0x19ba060828403c018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x359216007002000c2059028013c040019, 0x2080e4052019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x17c0b601b, 0x13601b, 0x19b80cf037814009a04c823810e01e, 0xcf037814009f04d025811c01e, 0xcf037817c0a004f825811c01e, 0x6781bc0be04f825811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0xcf387f82000f9075810407e01f, 0xb003800fe06102e014008201f, 0x30817c0b601f, 0xa0020008203e01a80c0052020, 0x1ac9cbb03ac1300900388140052020, 0xb0038010006102d814009e020, 0xd64e6e82c00e0060828410007903081640a0020, 0xb0038010006102f01700a0020, 0xd3783f81c00c804001640ac020, 0x1ac9d37e6eb2ee0e0064030417e080030817c0b2020, 0x184082021, 0x142021, 0x5a80f406a025, 0x1a40ce027, 0xcf466e4150028, 0x6798150028, 0x2080c405a029, 0x2080c405e029, 0x33ce0eb03880e8062029, 0x388104062029, 0x2080e406a029, 0x1b2307581e40d2029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0xaa807a02d, 0x608204082031, 0x162031, 0x1d80dc06a033, 0x166033, 0x22107582f01700b605a8290128034, 0x34dc0ba05a02b8158034, 0xcf383ac168034, 0x4ca034, 0x33d19770540260072035, 0x10407a035, 0x3e81e40ea035, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0xd21685416c036, 0x4ce036, 0x608204082039, 0x19e612702a0130039, 0x172039, 0xd37690417403a, 0xd65690c17403a, 0x7a03b, 0x1f408203d, 0x15509380fa03d, 0x17e03f, 0xe004001f20c105a82c0140040, 0x4e2040, 0x67982200a8048021c0a0041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x6082e4142041, 0x6082fc162041, 0x6082fc172041, 0x1640aa045, 0x18a045, 0xd4e69b4190048, 0xd6569bc190048, 0x1ac903081680b2049, 0x17c0b604b, 0x3981c80e206601d60dc06c03401920b8050026410e04c, 0xe603b01b80d0066832811804c, 0x7301d80d0066832818804c, 0x8841d60d4068033419004c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x1840ba04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x194907581680ac054, 0xd6481680ac054, 0x35921f808003e41d00d805b82d40ac054, 0x1ac906b03500ac054, 0x3c81840b2055, 0x1d40b2055, 0xd6481840ba056, 0x17c0b2057, 0x3c81840b2057, 0x1ac903c81840b4059, 0x30817c0ba059, 0x4081840ba059, 0x6b272ee1fe0e704001d60be04381840be059, 0xd64e6eb2ee09e04c01840be059, 0x4081e40c2059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x375627013201840be05b, 0x1f40c205d, 0x1550a404e026612c09380c205d, 0x1ba05d, 0x1be05f, 0x4081fc0fa061, 0x36a5b2307303900cc064, 0x1d40d2065, 0x1d2069, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0x1d6073, 0x7e82040fa075, 0x1ea075, 0x6c8c1fa0f507582d40f8078, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x6b241f0078, 0x364610007c83ac1d00d805e02e016a07c, 0xdd587f02000f907582f016a07c, 0x37561fc08003ac19a07c, 0x6eaf5921fc08003ac1ac07c, 0x6eac3f810007d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x55a07c, 0x6eac2000eb06f03041780b805b82c014007e, 0x6eac3fc100075837817c07e, 0x6eac1fc07e, 0xab0520266132096049c07e, 0x10e8248114086, 0x1108248114086, 0x6520114086, 0x38c0e606b032018e086, 0xcc03601700a004f8264110087, 0x648264112087, 0x67827c11e087, 0x126087, 0x4f826412e087, 0x6b826412e087, 0xcbb652412408a, 0x7041b00b8050026412808a, 0x1d608b, 0x7381dc0d0067832818c08e, 0x39c0eb06f033c18c08e, 0x6c01e00b105702b0150090, 0x12a093, 0x12e093, 0x136093, 0x1aa093, 0x6c93592093, 0x6601b00b8050026412c094, 0x3f01b40d203e41ec0f406c02f01700b505902b0150094, 0x8841fa0f907202f01700b505902b0150094, 0x8941e80dc06c0354188094, 0x2d4132095, 0x142095, 0x6b827c132097, 0x304142099, 0x6082e416a099, 0x6082e416e099, 0x7c8304172099, 0x2701270304172099, 0x1ba09b, 0x49e09e, 0x1c008003041780b805b82c014009f, 0x30414209f, 0x7f830417e09f, 0xe004001820be05e02e01600a0, 0x17a0a1, 0x1ba0a1, 0xd203ac1500a5, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01d00b0, 0x4ca0b4, 0x7c83041720b5, 0x30417a0b5, 0x7e83e41ea0b5, 0x4ce0b6, 0x7c83041720b7, 0x7c83dc1ae0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x3f41820bd, 0x74832418e0c5, 0x1c407203501900c5, 0x78834419a0c9, 0x7883a41a20c9, 0x7c83c41d20c9, 0x1d60cb, 0x78834419e0cd, 0x3741aa0cd, 0x3e010007883ac1d00d0, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae14d, 0x37ae161, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x44019f, 0x44819f, 0x45a19f, 0x46219f, 0x4421a5, 0x44a1a5, 0x4401b1, 0x4521b1, 0x44a1b5, 0x4401c1, 0x4621c1, 0x4381c5, 0x44a1c5, 0x4401c7, 0x44a1c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x43a1cf, 0x4401cf, 0x4401f1, 0x4481f1, 0x4521f1, 0x4601f1, 0x4401f9, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x43a1ff, 0x4581ff, 0x4601ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x1acb, 0x3755b23, 0x1b25, 0x1d60d806783341920b8050026411c087, 0x3ac1bc0d806783241700a004c8238110087, 0x15507002000c105c02c0140040, 0x7381d60de067833419208e, 0x37afac908003ac1c00c105c028012008604001840b205002000c0040008, 0xca483ac120010, 0x6eaf37021d08003ac17c0a004d02580c205f, 0x37ae0eb0700304152061, 0x33d0110054027812008702800c004001e, 0x37561fc08003ac0c205d, 0x6c8f59227008003ac1d00bc05c01840ba059, 0x6b241d60c804c01840b4059, 0x6601b00b805a8280132087, 0x1bd708003ac1c00c105c028012008703081640a0040, 0x1ac90b003800f206102c814004001f, 0x9c01d60c105c82400c2021, 0xcf304401500900438140060020, 0xdeb89c01d60e006082e412008703081640a0030, 0xdbee6e01d60c105c82d40c2059, 0xdebec8c4e00eb070030417209004381840b2050, 0x37afb22d6381840b203b0100064018005]
def ts : List Step := [⟨0xdeb84001d60e0060828012008703081640a0040,41,0x4f0104006800c008b010a04040800057030c0250049016900fc0110022800f0082059803b0167025e05ac0b6816e030a060c0c0809102fe026409d010e021e046c0b6016a026205e40750003⟩, ⟨0x6f5f37019e070028013208703e81840b8050020805001e00c,11,0x18001e805f019000c80370095013a04f4038803f⟩, ⟨0x1bd7d6488743f810007583801820b505882801320870308140082011,31,0x1b80bc009c01d8041006980da01b8036c06e8188001600c001180a0010204f4095012d00e205080bd817002dc003c03a8014000604dc0980179⟩, ⟨0x37afa9dcdc07f033c100075838016a0a004c821c0c20590280104060011,26,0x53806e006e02ec04e00ad01a6037006c80dd0310002c0068030004604dc09e013d00e205ec0b8016e02da003c001816f⟩, ⟨0xdebe9bc2000eb07003041700b5050026410e06102c8140082011,46,0x348065014c0420052806f0242044005c80cd019c01b80250080031404240c48075002804dc09e812a025604c00998179000601c408980ee01f803bc0a1013e02b205040bd815e027e05f8060817002dc05b40b5816f⟩, ⟨0x1b230fe04001d60bc05a82040c2041,5,0xd501b0027004e8170⟩, ⟨0xdeb888438010007583801820b805a82c0140094048021c0c205002080f8060029,26,0x34017a01be0418042006a027604c00860147019001b80c6011302f605780b8016e02da05ac097809a026e05e409e8071⟩, ⟨0x37ae10007583801820b805a828013209004381840b2050,46,0x908110019a033803d018d0140025c03800be00dc063003a81660080062c0bd815902c205540af00ee028204f809f80fc02fc04f4077812a025604cc0b40130018201c40b8016e02da05ac097809a030e04dc0bc8113⟩, ⟨0x6f5f3700eb054026012008703081640a0041,23,0x1f401b0048009202cc009800f002e017002d804100ae059809800ea000601c40b6816b025e026809b816f⟩, ⟨0x6a772ee16008003ac1c00be04c025810e08003081640a0020,23,0x58c0a300e000c603a403480bf01860320058806e00b005c00b700b300b602e002e005602d004c00b6816f⟩, ⟨0xd9184001f20eb06c03241780b805a82040c2041,6,0x9100d7019c027404d8133⟩, ⟨0x1bd708003ac1c00c105c02d414009004381840b2050,47,0x42007080bf01860640037019100a6009805c00b3014a035402c801700b8016c02d005d00ac0100005001400ea063c0c70113027004f40778168026003040750015000601c40b8016e02da05ac097809a030e04dc0bc816f⟩, ⟨0x6f5c4c810007583801b00c105c02c4140099048021c100061028010406a011,37,0x17a0078039c058814002e4057c056817b015e01b8021003f005c02940180023001c020409e802f00e205c00b7016d02d604bc04d0018001e01d400a0003026e04c00bc816f⟩, ⟨0xdebe6e04c80eb06482e01500a004c824010e06102f81640a003c0180080028011,20,0x2800510073806002f4017c018803202e602f00640130018200b8011803f006004dc0078003⟩, ⟨0xdeb89902000eb07002e01500a004c824010e08003081640a004101e00c0028011,35,0x5e801e00e7016205000b9015f015a05ec057806e032800fc01700a50060008c007013d005e0304038817002dc05b40b5812f0134003c03a8014000604dc098016f⟩, ⟨0x6f5c2000eb07003041700a004c824010e08003081640a0011,48,0xca00d0073817b028005780ac0157022003a009100a501aa029805d803600fa03380240049009406540c9812a025604cc060807102e005b80b6816b025e04440448018010c064804d000f00ea00500018187026e04c00bc816f⟩, ⟨0x37ae10007583801820b8050026412008703081640a0011,40,0x2b8057c08c80dc01a40140091000c014a008c00700d5019c023c040009c013a026c0cb000f027400bc09980c100e205c00b7016d02d604bc0448018010c064804d0187026e05e4001816f⟩, ⟨0x6f5f53a100075838017c0a8050026412008704001840be05902a0140060020,21,0x14500c403ac0b100e902f403800588069018601b005980b9019004dc09e813002e005b80b6816f⟩, ⟨0x6f5c2000eb07002e01500a004c824010e08003081640a805002080d4060029,32,0x2f4039c033814002c20354017015f02ba02ec003017b018400e80370198012e01a809d813d02600304001807102e005b80b6816b025e026809b807b⟩, ⟨0x6f5c2000f407583801700a8050026412008703081640a805002080d4060029,27,0xb40150122019804640ae015f01aa0370067009c013a026c0cc8139026603040b8016e02da05ac097809a026e01ec00d0003⟩, ⟨0xd648a404cc26412c04001d60c105c02dc1600a0030817c0b2054,12,0x26c038808e806601be01a406180b3017203200b8016e⟩, ⟨0x1bd708003ac1c00c105c028013209004381840b2050,63,0x2a0090015402a2053c0a000a502c0057c05680a602f602bc06100c700dc066c046008e010401f4067007700f001e80400081033402dc069004f002c006803d807502cc01000cb8127027404f4077813002660434060807102e005b80b6816b025e04440448018010c064804d0187026e05e4001816f⟩, ⟨0x364612807582a00ea03801800a4048008,9,0xca00e8032c014802a025004a409a012c⟩, ⟨0xdeb84001d60e006082e014009004381840b2050,49,0xe10210030c05f819000dc02000ce8053016602e0013005c00ac02dc0200016003401ec005001400ea063c0ce0018011202180888192027004e409d013d01de05a009800ea002a000c038817002dc05b40b5812f0134061c09b8179⟩, ⟨0x1b2308803ac1820b905a82a012006102c8140082005,13,0x4000ac005002e807501aa0610080011201de05a00980132⟩, ⟨0x37afac907583801820b905a02640c2059028010406a005,30,0x45005001bc004007100320186017803700660170060005d80ba0138045406a81010204049c09d013d021a05e4038816e012204440448018⟩, ⟨0x6f5c2000eb070030414009004381840b2050,41,0x53032000980400056033a010000b001a0014005003a818f0340006004480860222067c0508091033c05b80b6816b025e02680388187026e04e009c813a027a03bc0b4013002f203a800a8003⟩, ⟨0xd64e6eb2ee160070027813008003081640a0020,5,0xb800dc017005f8056⟩, ⟨0x6b27370160070027813008003081640a0020,8,0xd201b805980b800b8016c0328057⟩, ⟨0x37afac913804001d60e006082e012008704001840b2050,47,0x1b80be00b9024402cc0be8036014401f40670004008801ac00d007502ce068c01f00220012004c0078041034403540368137027a04cc0b4013002f203a8039010a01fe00600438164026a04b408281070342000c0b7016f⟩, ⟨0xdebeb2452027008003e41d60bc05c02a013c09804a024010e06102c8140060020,50,0x7d015b026c020c05a00ae009c0230047001100720674014000501980068005001900b8016c03a808800ac0598020017a0026060809b8138027204e808700ef025005a0098010d018203a800a81110030021c0b20135025a0414001816e⟩, ⟨0x37afac9cdc09942000eb06e02f017009e04c025012409003c01840b805902800c4040005,45,0x117016a046807d815c014602340af800400fc035006c007300fe024c01f0033006a00d001400220166003c004005c00b60104032805702cc04dc09c010e021e046c09a812d0182044400c008702e003540b7016f⟩, ⟨0xdebeb273ce0eb06082840c205c02c80c405202400a0044010005,15,0x17002a00b3006800d8051007d00080110022800f02d004c0039016f⟩, ⟨0x1bd7dd58a404e026612704001f20eb06e03601780b805b82a0128081030816c078038012008003e005,28,0x1f205700a581480230020c0af80e1009c047008a00c901a204d806f00ae002200d409d010e025404340888018010e059009a812d⟩, ⟨0x1bd7d6489c02000eb070030417009004381840b2050,59,0x48806700d700f2025804a01a80118023805980a50050017002d805a00c8022002b0040034e0068005012f00ea059c0d301a501aa030005e81a402e005b8093813801de04cc0b4013002f20304075001500e403f4085010b01fe044400c008702c804d40968105020e0684001816f⟩, ⟨0x1bd7d370a404e00eb054027813009004381840a0020,36,0x12400d00b480c600fc02380220045001e00a0020800a00ca015c0b3018200ec059c097813702700438087811b02d004c008680ea002a00600438164026a04b40828003⟩, ⟨0x6f5c4e0100075838018209004381840b2050,12,0x30a06a40b7016d02d606a8093817900e403fc08381a1⟩, ⟨0x37ae100075838018209004381840b2050,52,0x2220388047019101bc014805280cf013a0278003805a00ba04c80d1006400ac05b8020016d001400500b58075025e063c04f809a013206ac082810701fe042803901a1002a000c0750127026e04e009e80ef025803400b40130021a05e4060816f⟩, ⟨0x1bd7d6484001d60e006082e014009003081640a0040,55,0x47c0928122015402a409300d6024800ec05680c00162008c0128176003e006c000001201e402040ba0137021c043c094012a024600bc09a812d008605dc0a4814c02ae03900a7015201c601d4098017902d604bc0b381660096013407b80e5035803bc0b78171⟩, ⟨0x1bd7d6484001d60e0060828013209003081640a0040,14,0xc0006601aa040c08101ad027a04b8021817701ca06b00778099⟩, ⟨0xd6404402000eb06c03041700a805002641260900308140080011,46,0x8f00ab01e002a80930124015800fc05800250048007c00d8001002403c80408159029405540a98174028204f809f80ee01f0043808780ef025404ac091802f026a04b40b50131008601d8097816b02da03d007980f6⟩, ⟨0xdeb84001d60e0060828013209003081640a0040,36,0xdc031006280b201bc02e805b00c002ca03540888102030806bc076816602ce04bc0b5816d035c026409b813d026a04b40bc80c102e004c8097004302ee03940d600ef⟩, ⟨0x1bd7d6484001d60e0060826410c06102c8140082011,51,0x3f803180e600e005d407880c800dc027406c8064015a007001f80b1004a009000f801b000005ac0230014025e01d40b3817b02cc05740ab0150028603b407180e401ee013409b813d025200bc0b4013002f205c009700e501de010c0b78171⟩, ⟨0x37561990b004001d60e0066828013e09a04b02380c205c028010404001e,9,0x6e0190027403080d90284057809f013f⟩, ⟨0x6f5c2000eb070030414009904801840b2050,47,0x1f006a802b0204024407c01b200ca00e8056001e003800fc01180250048006c07980f401ea000407680460028059803b0167025e05ac0b681b1036004dc09c813d005e05a80988179018205c0097004302ee03940d600ef⟩, ⟨0xdebeb242000eb070030414009003081640a0040,32,0x500198016008c010c059003a81670222059808b011201da06b407b8138026004d40968179008605dc06a805d00aa06cc09700e5035803bc04c8171⟩, ⟨0x37afa6e07581840b60500148064022005,14,0xb4807e012401100228036002e00480078137021c043c08d8043⟩, ⟨0x37af9e605402600a00300100064022007,12,0x12000980330038003a00700118024026e04e00160076⟩, ⟨0x6f5c2000eb070030414009003081640a0040,57,0x2100cc009c0288164012202140888174013005340ad0110024403380238081036c00040da80ed0058059803b0167025e02900b5816d0368026409c010e021e046c095012b005e04c40998135025a05e4021817700b4035402e812e0164016c02e0055036603940d600ef⟩, ⟨0x1bd7028010405202000c804802200a,12,0x4c00e000e80230048000002c802c008c005009b8138⟩, ⟨0xca483ac150028,11,0x3dc0b680ed02d60598097807500ec03bc0980171⟩, ⟨0x37ae10007583801820a004801840b2050,18,0x1004c0040016c00a01b800aa06dc0d98137005e010c0bb81b901ca06b00778179⟩, ⟨0x1bd708003ac1b809e04902180b6035010006402e011,20,0x1e0000019802101b601900ae80ed01c604a8096802f02d004c00b8012e01ca03bc0260051⟩]
def os : List (Nat × Nat) := [(391,0xdeb84001d60e0060828012008703081640a0040), (392,0x6f5f37019e070028013208703e81840b8050020805001e00c), (393,0x1bd7d6488743f810007583801820b505882801320870308140082011), (394,0x37afa9dcdc07f033c100075838016a0a004c821c0c20590280104060011), (395,0xdebe9bc2000eb07003041700b5050026410e06102c8140082011), (396,0x1b230fe04001d60bc05a82040c2041), (397,0xdeb888438010007583801820b805a82c0140094048021c0c205002080f8060029), (398,0x37ae10007583801820b805a828013209004381840b2050), (399,0x6f5f3700eb054026012008703081640a0041), (400,0x6a772ee16008003ac1c00be04c025810e08003081640a0020), (401,0xd9184001f20eb06c03241780b805a82040c2041), (402,0x1bd708003ac1c00c105c02d414009004381840b2050), (403,0x6f5c4c810007583801b00c105c02c4140099048021c100061028010406a011), (404,0xdebe6e04c80eb06482e01500a004c824010e06102f81640a003c0180080028011), (405,0xdeb89902000eb07002e01500a004c824010e08003081640a004101e00c0028011), (406,0x6f5c2000eb07003041700a004c824010e08003081640a0011), (407,0x37ae10007583801820b8050026412008703081640a0011), (408,0x6f5f53a100075838017c0a8050026412008704001840be05902a0140060020), (409,0x6f5c2000eb07002e01500a004c824010e08003081640a805002080d4060029), (410,0x6f5c2000f407583801700a8050026412008703081640a805002080d4060029), (411,0xd648a404cc26412c04001d60c105c02dc1600a0030817c0b2054), (412,0x1bd708003ac1c00c105c028013209004381840b2050), (413,0x364612807582a00ea03801800a4048008), (414,0xdeb84001d60e006082e014009004381840b2050), (415,0x1b2308803ac1820b905a82a012006102c8140082005), (416,0x37afac907583801820b905a02640c2059028010406a005), (417,0x6f5c2000eb070030414009004381840b2050), (418,0xd64e6eb2ee160070027813008003081640a0020), (419,0x6b27370160070027813008003081640a0020), (420,0x37afac913804001d60e006082e012008704001840b2050), (421,0xdebeb2452027008003e41d60bc05c02a013c09804a024010e06102c8140060020), (422,0x37afac9cdc09942000eb06e02f017009e04c025012409003c01840b805902800c4040005), (423,0xdebeb273ce0eb06082840c205c02c80c405202400a0044010005), (424,0x1bd7dd58a404e026612704001f20eb06e03601780b805b82a0128081030816c078038012008003e005), (425,0x1bd7d6489c02000eb070030417009004381840b2050), (426,0x1bd7d370a404e00eb054027813009004381840a0020), (427,0x6f5c4e0100075838018209004381840b2050), (428,0x37ae100075838018209004381840b2050), (429,0x1bd7d6484001d60e006082e014009003081640a0040), (430,0x1bd7d6484001d60e0060828013209003081640a0040), (431,0xd6404402000eb06c03041700a805002641260900308140080011), (432,0xdeb84001d60e0060828013209003081640a0040), (433,0x1bd7d6484001d60e0060826410c06102c8140082011), (434,0x37561990b004001d60e0066828013e09a04b02380c205c028010404001e), (435,0x6f5c2000eb070030414009904801840b2050), (436,0xdebeb242000eb070030414009003081640a0040), (437,0x37afa6e07581840b60500148064022005), (438,0x37af9e605402600a00300100064022007), (439,0x6f5c2000eb070030414009003081640a0040), (440,0x1bd7028010405202000c804802200a), (441,0xca483ac150028), (442,0x37ae10007583801820a004801840b2050), (443,0x1bd708003ac1b809e04902180b6035010006402e011)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 391 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1790b945b82cd1560aac54229a14209c44d626a13389984b825b12b88b44581f90f087743b01d50de86e43701b10d606883141890c3861030217d0ba03bc19e0c306082f816e0b205702a0126090047820c0fc07c03c01dc0ea07202e813008c0370140020008003 else (if page<2 then 0x34999c8cd264f30f9860c2e60f3069828c105b82c6158ca8653129594a0a4e51326d13409784b0256120c90247f23c11dc8ea46822b114885842821310888244071ff0ff07f63d41e70eb47023711b60dac6b83571a80ca06483221908c8063c31d18d8c3c61a30c else 0x53ba9d94e2a70536a9754b8a55524a92147aa3b51ba8d53e49f14e4a6dd3689b34d6a6a532e9874b5a52d26e93648624191c88e146e22f917a8bc45d22e116889f43fa1790a2824411a0890308174041f0cf7e7bc3dd9e44eec76f3ac1d44e9a7443961c78e3670d)) else (if page<5 then (if page<4 then 0x76f3aedd32e957443a0dd02e7e73db9cdce0e6f7373869be2dec6d53651b26cfc67d33c19b4cc465932a592cc9164831b98dac6362d310187cc3c61b30c585cc1e60e2fd57e8bf25f8afad7d4bde5e9af11782b7c5ad2d29658acd55d2ab9552a94549aa4150ea7a else 0x975cbaa51526a924c8be4392028fac7823b91cf8e0c6fa3791bb8dd46e236f1b68dac6d234d19e8c2c4ba22d11288443ee1db0e785a42c210908283b416a0af052827411e08b04081a40c605d0077fdbf91f46f687ad3d41e8cf397973cb1e56f207773bb1dd4ee7) else (if page<6 then 0xac7d622af1571ab5d58eabf4fea78d3ba9d14ada4d52667f53f99f9cfca7dd3ed9f64faa7cd3df9eecf6e7873b29d4cea27493a19d04e7e73d3949c9ce167073829c0cd466a134d9a5cd2a68133999a4cca66332d98b4c2e6132f897bcbd65e92f2978cbc25db2ec else 0x5672b3759aacad652b27591))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5123 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5123 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5123 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5123 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5123 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 50, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5123 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 370) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5123 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5123) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg370 : ∀ k : Fin 3, 5240 ≤ seedRef (370+k.val) ∧ seedRef (370+k.val) < 5301 ∧ seedMask (370+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (370+k.val)-5240) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 370 ≤ i) (hi : i < 373) : 5240 ≤ seedRef (i) ∧ seedRef (i) < 5301 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-5240) := by
  have h := origin3Pg370 ⟨i-370,by omega⟩
  rw [show 370+(i-370)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5240 ≤ i) (hi : i < 5301) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-5240) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5240+(i-5240)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-5240) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg373 : ∀ k : Fin 1, 5301 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 5357 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (373+k.val)-5301) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 374) : 5301 ≤ seedRef (i) ∧ seedRef (i) < 5357 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-5301) := by
  have h := origin4Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5301 ≤ i) (hi : i < 5357) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-5301) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5301+(i-5301)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-5301) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg374 : ∀ k : Fin 3, 5357 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 5415 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (374+k.val)-5357) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 377) : 5357 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-5357) := by
  have h := origin5Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5357 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-5357) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 5357+(i-5357)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-5357) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg377 : ∀ k : Fin 14, 5468 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 5533 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (377+k.val)-5468) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 391) : 5468 ≤ seedRef (i) ∧ seedRef (i) < 5533 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-5468) := by
  have h := origin7Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5468 ≤ i) (hi : i < 5533) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-5468) := by
  simpa only [show 5468+(i-5468)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-5468) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5533, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs373 : i < 373
  · by_cases hs370 : i < 370
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs374 : i < 374
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs377 : i < 377
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<53) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<53) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8]
  by_cases h : i<5533
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5533 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5533) hj
    change Sat f (wantedMask (i-5533))
    rw [q]
    exact outGood f good _ hj
