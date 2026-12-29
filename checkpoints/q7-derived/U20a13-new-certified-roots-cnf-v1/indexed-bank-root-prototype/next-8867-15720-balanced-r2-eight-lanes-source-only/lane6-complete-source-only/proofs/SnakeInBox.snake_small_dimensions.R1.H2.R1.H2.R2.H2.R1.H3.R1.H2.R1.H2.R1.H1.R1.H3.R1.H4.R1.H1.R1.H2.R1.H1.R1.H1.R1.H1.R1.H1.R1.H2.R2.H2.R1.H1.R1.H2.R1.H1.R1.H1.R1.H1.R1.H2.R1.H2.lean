import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xcbb002800c004, 0x6c9358e0ba05702b011405a02b0150024004, 0x10e004, 0xcbb0248114004, 0x6f5c08802400a0030010005, 0x37afb2308003e41e20eb06082c01500a0040010406a0300148080010005, 0x6c8c2500f007582a007003001780a4010005, 0x148044012005, 0xcdd02601240900148048012005, 0x148064012005, 0x4401a005, 0x9401a005, 0x26005, 0x36813405e02e016a0b2052025007803801900a4028005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0xd402a005, 0x12805401a007003001680a4032005, 0x9402a00d003501800a4032005, 0x1b23cdc83ac15007101a80c0032005, 0x34dc2ac09403ac1620910340100032005, 0x1a80a404a005, 0x9a02d007603801b80d4052005, 0x3647a6e09a03f41ea0eb03c0104052005, 0x36fba6e13804d01d60c105c8264052005, 0x1b23cf303ac15009803880d4060005, 0x148044012007, 0xf806402e007, 0x1b806402e007, 0x1b807c02e007, 0x9c02e007, 0x1b80a404e007, 0x3380a404e007, 0x4400600200088038018008, 0x8800bc05202000f8044018008, 0xcdc04601300380100058028008, 0x46006e035010007c032008, 0x9402a00d00380148098048008, 0x9402a00d003801800a4048008, 0x364612807582a00ea03801800a4048008, 0x9402a00d003801800a404c008, 0x930148064014009, 0x1d600b, 0x6f5c0c205b01d808002800c, 0x47813c05e01f007c02c00e, 0x8f02780bc03e01d808003e00e, 0x6f5c0dc03e01800bc04c00e, 0x11e00f, 0xcbb0240114010, 0xca483ac120010, 0x1880b4052011, 0x2080c4052011, 0x6f5f6fdac9080838018205c02c8104062011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x32ec013, 0x9a02d00e803c01c00d4048014, 0xd4032015, 0x1f80dc04e017, 0x5b80dc066017, 0x5b80e406e017, 0x1640ae017, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x1c80d4052019, 0x2080e4052019, 0x12700e4052019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x2080fc06e01f, 0x3f80fc06e01f, 0x1c006082f01700b005001fc07e01f, 0x1d60b1048810407c020, 0x3081640a2021, 0x3280d4052025, 0x1b40ca025, 0x1d40ca025, 0x1dc0ce027, 0xcf466e4150028, 0x6798150028, 0x3880c405a029, 0x3880c405e029, 0x33ce0eb03880e8062029, 0x388104062029, 0x1a140758104062029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x342d9e705702b005c02c, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x3e81c40da02d, 0x3881b40a2031, 0x162031, 0x6d01780b805a8290126034, 0x22507202f01700b505602a0126034, 0xda03d01780b805a8290128034, 0x34dc0ba05a02b8158034, 0xcf383ac168034, 0x4ca034, 0x10407a035, 0x1f407a035, 0xd6483f00fe07103601700ac035, 0x359210107883ac1c00c104001840b2035, 0x3e81e40ea035, 0x6eac3f810007581e40ea035, 0xdb02f81700b7059029812c036, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3c81dc0ce037, 0x5e010007903b01d00d0038, 0x172039, 0xd37690417403a, 0xd65690c17403a, 0x7a03b, 0x3e81ec0b603b, 0x359217c07e02000fe06c02e01640ac03c, 0xbe03f010007d03a01b00b803c, 0x1b7dd9183d416a08003c01b00b803c, 0xbe03f010007d03d01b00b803c, 0x1f408203d, 0x15509380fa03d, 0x1bab0bf04041f20c103b01b80bc03e, 0x17e03f, 0x15507002000c105c02c0140040, 0xe004001820be05e02e0140040, 0x4e2040, 0x6082e4162041, 0x6082fc162041, 0x808304172041, 0x80830417a041, 0x18a045, 0xeb06602c01400910438138098048, 0x7201d60e806c024011008703881840a2048, 0x1ac80e406401d60e806c032416008804381840a2048, 0x3539a6d0e403a01b00d0067822010e048, 0xd4e69b4190048, 0xd6569bc190048, 0x3081640a2049, 0x3595a9b067033009c04c, 0xeb06e033c19a0a0048822010e04c, 0xcc03ac1b00d0067833418c0b8050026410e04c, 0x7e83ac1a00bc050024c12204c, 0x7301d60dc066832412204c, 0x6a743980eb06e034012204c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0x6a744420eb06a034019004c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x3881840a204d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3881840a204f, 0x3081740b2051, 0x30817c0b2051, 0x4081840b2051, 0x69bf2900eb04881c40c2051, 0x6c8f59022008003ac1600a004882200c2051, 0x6c8f59022908003ac1600a004882200c2051, 0x3881bc0da051, 0x1a2051, 0x194907581680ac054, 0xd6481680ac054, 0x1ac903c81840b4059, 0x37afac912c07e82020f1075838018208003c81840b8059, 0xdbee6e01d60c105c82d40c2059, 0x1b2059, 0xe706382fc0f7075833c19a0c906082fc12008604001f40bc05b, 0x3f81f40f605b, 0x1bab13809900f805b, 0x1b605b, 0x37560fc04001e80e8061, 0x37ae0eb0700304152061, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x1e2071, 0x35920fc07002000f4074, 0x1ea075, 0xd9183e01d6078, 0x6b241f0078, 0x1bab07c03c41d60d006082d016007c, 0x37561fc08003ac19a07c, 0x6eac1f807c, 0xdd587f82000f907582f816e07e, 0x6eac1fc07e, 0x10e8248114086, 0x1108248114086, 0x1128248114086, 0x6520114086, 0x31c0ae04f024011e086, 0x34c0e605702a014e086, 0x1ac90cc03681b00b80500264110087, 0x4c8244112087, 0x648244112087, 0x648264112087, 0x19907403601a00c904c8244118087, 0x1d60d806783341920b8050026411c087, 0x67824411e087, 0x33702700cc03e41b00b80500264122087, 0x6a701f00f007583601a00cf06482a0122087, 0x1d60dd0678324122087, 0x6601b00b80500264128087, 0x1d60d806783341920b8050027c132087, 0x6601b00b805a8280132087, 0x27012706601b00c105a8280132087, 0x67832418e087, 0x6401a00a00488238118088, 0x6401a00b00500244118088, 0x6401a00cd0580280122088, 0x6601b00a004c8258128088, 0x6601b00b80500264128088, 0x3300d805c026412c088, 0x648264122089, 0x8741dc0eb068033c124089, 0xcbb652412408a, 0x7041b00b8050026412808a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x12a08d, 0x7381d60de067833419208e, 0x67827c12208f, 0x6f833c13e08f, 0x6c01e00b105702b0150090, 0x7341a00cd0580280124091, 0xc8034019e0cd058028013e091, 0x304142091, 0x788304162091, 0x12a093, 0x12e093, 0x166093, 0x1aa093, 0x6c93592093, 0x6601b00b8050026412c094, 0xda03d01780b805a82c8148094, 0x4420f407202f01700b505902b0150094, 0x1ba095, 0xdb03d817c0b805b82c814c096, 0x304142099, 0x6082e416a099, 0x6082e416e099, 0x7c8304172099, 0x2701270304172099, 0x49e09e, 0xe004001820be05e02e01600a0, 0xd203ac1500a5, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x8083041720b1, 0x80830417e0b1, 0x8083c41820b1, 0x9c42020b1, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x7c83041720b5, 0x30417a0b5, 0x4ce0b6, 0x7c83041720b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x8083e41820b9, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x93c1be0bf, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x74832418e0c5, 0x7381dc0de068033c1940c6, 0x7c83c41d20c9, 0x1d60cb, 0x3741aa0cd, 0x3f41ba0cd, 0x3e010007883ac1d00d0, 0x3e80fc07c03d41c80d4, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x8083e41ee0f5, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae135, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x43a18f, 0x438191, 0x440191, 0x448191, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x4381a5, 0x4421a5, 0x44a1a5, 0x43a1a7, 0x4521b1, 0x4381b5, 0x4421b5, 0x44a1b5, 0x43a1b7, 0x4401c1, 0x4581c1, 0x4621c1, 0x44a1c9, 0x4521c9, 0x4381cd, 0x4421cd, 0x43a1cf, 0x45a1cf, 0x4521e9, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x44a1f9, 0x4481fb, 0x4581fb, 0x4601fb, 0x4421fd, 0x4481ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3485a17, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x1acb, 0x3755b23, 0x1b25, 0x37ae0eb07003040c2050, 0x37afac9cdc0a404e0258127073839819007583401920a004c82440bc059027013007c03c0148090040014, 0x34de0eb05802801320920488138098048, 0x7583601a00b8050027c1320910438138098048, 0x10007883ac1b00d00608264124091, 0xd4e87382200eb068032410e0300100044010005, 0x6f5f6479e707582a00e206102d80e00600290100064010005, 0x1b23d3703ac1820b905402400c205901800a4010005, 0x7c02000f907883ac1a00c9, 0x6f5f647ac914804001d60c105401840b2051, 0x32ec10007883ac1b00d006783341920b8050026411c04c, 0xd91e5d822010007583601a00cf06683241820b804c81c00980290100044018008]
def ts : List Step := [⟨0x6f5f647a6e08003ac1a00cf06683241820a804c82400e006102c8130040005,17,0x84006600600be0180026604dc09680ae000e0154005003002d205a809500e2⟩, ⟨0xdebec8f590100075830415009003081640a2005,57,0x8d01be031003180ad00cc005400200890130025c07f815302ac05340a4015c02b4056c08e817d0178011c00780410302027804d00b80014001c01b0035006e00c00810103022403880930127023c04b80b700a8025a02b8027808e012004b002a816902d404a80b78171⟩, ⟨0x1d60d806783341920b80500264122087,2,0x6700cf⟩, ⟨0xd3706d01d60bc05c0290126034,5,0x6300cc04080818112⟩, ⟨0x1bd71560aa85202580e006d02000c105e02e01640a4050027812805e026010007802900f805001c005,15,0x3401e803c005801c8086810a010202700b38083010804d409b80fd⟩, ⟨0x1a6e0db03ac1820b805902c414c096048810404001f,8,0xde01c4025804e010c04080818112⟩, ⟨0x37afb2314804001d60c105c02a013207103081640a2005,65,0xa6030c0614008018400fe012407e813201ce00bc04a00d80190025c07f80bf027e053c0a50156029a05200b281440282050807080dd01e003b807780e0018c060c072009a013c0274050010301c40494098812902dc04040540173015c0288027805502d205a8095016f01d803780470171012004b00c1017e⟩, ⟨0x1bd7d918a402000eb06082e015009903081640a2005,19,0x3740a200ef014c05e407680b8030e04b805400ae01d803780470171012004b00c1017e⟩, ⟨0xdebec8c520100075830415009903081640a2005,33,0x16500dc0294007008500d2004004200bc00cc042800c00fb01f201d40c400de026e0408081811202e604b4047009002580154095016f02e203b00c1017e⟩, ⟨0x1ac8075832414009104381c40c2051,9,0x9201a4026804f009d014005b809600cb⟩, ⟨0x6c8f59010007c83ac18209104381840b2051,21,0x8c0280054c0af015c023a041007680b80314032c0930127025c02a0057008e02e2024009600ec⟩, ⟨0x1bd7d91e9b82000f907583041700b105402601260910308144040005,41,0x71018200ec02f80280046004402700860086005009901660128019008600660032016c04e80b801da018809a01360204040c0890124025c04bc09400a802e603b00048055001e01040b5012a⟩, ⟨0x1bd7d91e9b81d60a803881840b60380180080032005,20,0xec00ac0b6000b00bc00980030011026c040808181120012003c05c805b025e04a002a812a⟩, ⟨0xdebec8f4dc24e08003ac1820b805902c01500a004a01c40c205b02c8144032005,31,0x1e003e007601ea04280b6015002ce045002f00820108018402b805600b206340220102020604480920131025204b4050804f014601540950047⟩, ⟨0x6f5f647ac808003ac1820b805802a00e206102c8144032005,41,0x11501fc039804b815102ae05580a0013c027a03ac07380fd031c026804f009d014005b8054008e012004b007600a9008a011807700f001c003180c580bc008e06080b4816a025405bc0b880e2⟩, ⟨0x1bd7d91eb202000eb06082e015009803081640a2005,60,0xb405b0002807600c8043003c8109018002cc00b80bb0104043c0a9016102c0057c0ae015b023a02dc05c018f031804dc0810112024804b80988129015005cc057004f01460238048012c01d8002402a80a9008a011807880e0018c062c05e0047008206080b4816a025405bc0b880e2⟩, ⟨0x6f5f64629008003ac1820a803081640a2005,40,0x4e00e402d00690108059c0b6004a00ec009000b001500e20198085010e021601d40c800bc008e003c0048041031204d009b01370204040c08901310252013c0b50055025405bc0b8817e⟩, ⟨0x197608003c41d60d8068033c19a0c905c028013209604a024010c04c,19,0x47008d80e80242031c04c015d02ae04ec0ab0144028205080bf80f302060498093811e⟩, ⟨0x1bd7d91e9b82000f107583601a00cf06683241820a804c82581280900430200098007,37,0x7400e601b405a80be00a001880128028003e017003880bc00cc03e807d80f900ea064807c013602700408081811202480494097812802e60068018016902d4038802a812a⟩, ⟨0x6f5f4dc1f80e706d836818e08003e41d60e806c033c19a0c906082f01700a6052026012609004302000fa05e02d80a4040007,23,0x1bc038801c0046010801d00af0308044009a013a0204040c08900ef01e00068018016901c401040b5012a⟩, ⟨0xdebec8f590100075830415009003081640a2004,74,0x11801c007401c4033010e021601d40ca00c8012e03fc05f816102ae053c0a5013b02ac05340a4016502b805680ad811d02fa000405e0046008a011c0208193013c026805c001a006c00d401b8030026804080818112024a04b80b8016e015005cc05700a2009e028c04700900258015401c0002000000a807780ee000603880b4816a025405bc0b88174⟩, ⟨0x69b855829012c070036c11e08003ac1820bc05c02c81620a604f025812205e026008001c007,15,0x740160072010202700418084030c04c409480ec01fa01240b5012a⟩, ⟨0x3647ac814804782000eb06082c815009904b025012208603081640a2007,47,0x21007e0085032c03f4073802f02640360090009701c8025404d009e013a028005c00ed01900544053013f029e05280ab0145028805040a100db01bc040c092812e02dc040405400ae0144013c0b7808e02e2024009600ec⟩, ⟨0x6f5f3700a804c01a006a0300148080010007,8,0x3c00a00118042007404d009b0041⟩, ⟨0x1bd7d91e9b81d60d006082a013009304882000d005c02600c0040007,37,0x7b00a4014405a8020004c00a003f0043010805a00600132012804300330068033004d809c8102020604480920125025e04a0098812902e603b0014804102d400a802a812a⟩, ⟨0x6f5f647a6e075830415009804982440e206102d81640a2007,33,0x7d00f201e00600076012805b008a005e0108018402b805600b2066402d809d027204080818112025e04a00988129015005cc050804f0146015409500ec⟩, ⟨0x34dc1c00da04602000eb06082f01700b0052028013009301c0080010007,12,0xe0012400e001b004600e80c200fe020401040b5012a⟩, ⟨0x1a6e0fc07d03801b408c04001f20eb07403601820b8058029014009804980a4040007,16,0x2120430089819b008602080878124026204a40788029008205a8095002a⟩, ⟨0x37afb2314804001d60c105401840b2051,65,0x23003800e80388066021c042c03a819c01fe05480b08160029a05200af815c02b604740be80ed0170066800080bc0052011802280470082065c076019501e003b80778000000600080c8803802d201540b5012a011c05bc0b8817e026804d4081010302240388015012e02e005b809600a8015c013c0480174⟩, ⟨0x6f5f647ac9d3703ac1c00c104c82400c2059,33,0x14602c8035407c80ac00cc02f00360116017000dc063003001c005a40b5012a0204040c08900e2025c040405700a1014606740ba80b4024603c807c0174⟩, ⟨0x1bd7d91eb242020eb06783341920c105c02a013209003881840b2051,75,0xb8029805d016a020003000b6014e05b403d005800ee00f8016802c00fe013406000c202320468080008b01d2025c0a8815902a8052c0ab01450288050802400fd005e024c06a00ce026a04e409d0102020604480920125025e04a0098812902d602a00b980ae0144028402780a3012003e005c809d01ae0330063003102d401500b48030006e03880958172⟩, ⟨0xdebec8f593a9d08083ac1920c1054026412007103081640a2005,30,0x1c806d00d4005400800b10156019c0850084017803e4043811100ea067c02a016a02d2026c04f8030013a028001b813701c404ac0b98172⟩, ⟨0x6f5f647ac9075838018209904801840b2005,39,0x3240660087018a050c0420162016405a005600ab00d004c805e006c022e045805c01a0011e05bc0cf00f801c404b80988129020202b805080a3012006740ba80b4024603c80b90174⟩, ⟨0x6c8f5939b808083ac18209804801840b2051,10,0x8b00b8017a00dc0238030008205a4071012e⟩, ⟨0x3647ac9cdc83f01d60a803f81c40b805602880d4032005,3,0x1840358013⟩, ⟨0x37afb23d6484041d60c1054026012007103081640a2005,34,0xbd8059008602100b40068034604c80610119023402a805e8046008a011c0200030006e0388098812902e60284027816a001001500d100f2001805ac0958174⟩, ⟨0x37afb23d6483ac1c00c104801840b2005,49,0x17a0068056001800c60108058c020003f02d002b00238068026402f00360117022c02e00d2008f02de0020095005402d406880d0813301c404b8098812902d604ac08080a80142013c0518090033a05d405a0123001803c80b90174⟩, ⟨0x6a741d60d806802e0140099048821c09c04c,12,0x27a026406c011f0306039004900cf0136027c0650172⟩, ⟨0xeb06c03401700b005002641240910438138098048,12,0x1a603d80a18095027c03a806d008a019402380d3012c⟩, ⟨0x6f5f757ac9cdc0a404e025812704041f20eb06803241820b804c824410e05e02c8138098029012008003e014,21,0x176009804fc0ab815600e405100a081420138034003f80c00264030808c811a026204a405700ec⟩, ⟨0x6f5f757ac9cdc0a402020f007583401820b8054026412208702f016409c04c02400a4040005,33,0xcd020003900ac80910288034406b01a8002a0040085006802ce04200d3808e034c012407e817802480494098812902dc04b008080ae01e403b00b90174⟩, ⟨0x6f5f647ac9ca40a401d60c1054026412207103081640a2005,21,0x840030021c0d4805502d404a805200c6026e03880540173025a02880278090033a02e4050009d⟩, ⟨0x37afb23d648a401d60c1054026412207103081640a2005,31,0x3d804b00dc02aa050806180c40306041406f009b013e05dc047816f025405a80b480e00354027405000e2015002b8048019d01e403b00b90174⟩, ⟨0x37afb23d6483ac1c00c104c81840b2005,35,0x3240650087018a050c0420162016405a005600ab00d004c805e006c022e045805c01ab01c404b80988129020202b805080a3033a05d405a012301e403b00d28174⟩, ⟨0xd4e83ac1920a0048821c09c04c,6,0x6900920136027c0658172⟩, ⟨0x359212807e02a00fe07103401700ac05101a80a4032005,3,0x1840358012⟩, ⟨0x37afb23d64e9b82020eb06082a013007103081640a2005,29,0x18d00b2010c042016800d006b809900c20232046805500bd008c0114023805b008201540b5012a026c04bc0940131025205cc050804f⟩, ⟨0x37afb23d6483ac1c00c103881840b2005,52,0xca044405d80ba00ce02c00d180c0018403d808c811a012e025807f80a9017a05a80aa814c028e0118022804702d2030c01f80e0035a026c052008f02de06bc04e80a001c402a00b980a1014602400ce81750168048c07900ec034a06b00b90174⟩, ⟨0x1bd7d91eb241d60e006081840b2005,50,0x3280e501fe019c04380880176038c0a7014902d4021005d016402c401040b400b0015802ac02380680184030009900bc00d8046008b8116020e02e00d801ac01d80694079012e026204a408080a802e60284051819d02ea02d00918174⟩, ⟨0xa402020eb06c034019e0cd0648304150099049824410c04c,44,0x26003dc091010d01e8027008500fd02d004c80738106020a042004a00d801b2032004b80ff027e053c0a5016002ac05340a401440282050806d80de0206049009281310252040407600e401de03b807800f1⟩, ⟨0x37ae0fc05402000fa07a03881a00b805101a80a4032005,6,0x3e806100d4004809b0139⟩, ⟨0xdebec8f590290075830415007103081640a2005,53,0x18d00b2010c042016800d006cc05800c00264030808c811a015202f00230045008e01040d900e0018c0628076009a013c00c002d809d014000dc071012f025004c4094816e015005cc05700a1009e028c0ce808e012004b002a816902d404a80b78171⟩, ⟨0x1bd7d3703ac1b00d006783341920c105c02c013208703f81780980290100044018008,27,0x1d80b6002d00bc013404b803202a205580108022028a050801780490126033806a0133026a0408081811202d404a807c00d7⟩, ⟨0x36fba6e09a04041d60c105c8264052005,3,0x21000c0087⟩]
def os : List (Nat × Nat) := [(385,0x6f5f647a6e08003ac1a00cf06683241820a804c82400e006102c8130040005), (386,0xdebec8f590100075830415009003081640a2005), (387,0x1d60d806783341920b80500264122087), (388,0xd3706d01d60bc05c0290126034), (389,0x1bd71560aa85202580e006d02000c105e02e01640a4050027812805e026010007802900f805001c005), (390,0x1a6e0db03ac1820b805902c414c096048810404001f), (391,0x37afb2314804001d60c105c02a013207103081640a2005), (392,0x1bd7d918a402000eb06082e015009903081640a2005), (393,0xdebec8c520100075830415009903081640a2005), (394,0x1ac8075832414009104381c40c2051), (395,0x6c8f59010007c83ac18209104381840b2051), (396,0x1bd7d91e9b82000f907583041700b105402601260910308144040005), (397,0x1bd7d91e9b81d60a803881840b60380180080032005), (398,0xdebec8f4dc24e08003ac1820b805902c01500a004a01c40c205b02c8144032005), (399,0x6f5f647ac808003ac1820b805802a00e206102c8144032005), (400,0x1bd7d91eb202000eb06082e015009803081640a2005), (401,0x6f5f64629008003ac1820a803081640a2005), (402,0x197608003c41d60d8068033c19a0c905c028013209604a024010c04c), (403,0x1bd7d91e9b82000f107583601a00cf06683241820a804c82581280900430200098007), (404,0x6f5f4dc1f80e706d836818e08003e41d60e806c033c19a0c906082f01700a6052026012609004302000fa05e02d80a4040007), (405,0xdebec8f590100075830415009003081640a2004), (406,0x69b855829012c070036c11e08003ac1820bc05c02c81620a604f025812205e026008001c007), (407,0x3647ac814804782000eb06082c815009904b025012208603081640a2007), (408,0x6f5f3700a804c01a006a0300148080010007), (409,0x1bd7d91e9b81d60d006082a013009304882000d005c02600c0040007), (410,0x6f5f647a6e075830415009804982440e206102d81640a2007), (411,0x34dc1c00da04602000eb06082f01700b0052028013009301c0080010007), (412,0x1a6e0fc07d03801b408c04001f20eb07403601820b8058029014009804980a4040007), (413,0x37afb2314804001d60c105401840b2051), (414,0x6f5f647ac9d3703ac1c00c104c82400c2059), (415,0x1bd7d91eb242020eb06783341920c105c02a013209003881840b2051), (416,0xdebec8f593a9d08083ac1920c1054026412007103081640a2005), (417,0x6f5f647ac9075838018209904801840b2005), (418,0x6c8f5939b808083ac18209804801840b2051), (419,0x3647ac9cdc83f01d60a803f81c40b805602880d4032005), (420,0x37afb23d6484041d60c1054026012007103081640a2005), (421,0x37afb23d6483ac1c00c104801840b2005), (422,0x6a741d60d806802e0140099048821c09c04c), (423,0xeb06c03401700b005002641240910438138098048), (424,0x6f5f757ac9cdc0a404e025812704041f20eb06803241820b804c824410e05e02c8138098029012008003e014), (425,0x6f5f757ac9cdc0a402020f007583401820b8054026412208702f016409c04c02400a4040005), (426,0x6f5f647ac9ca40a401d60c1054026412207103081640a2005), (427,0x37afb23d648a401d60c1054026412207103081640a2005), (428,0x37afb23d6483ac1c00c104c81840b2005), (429,0xd4e83ac1920a0048821c09c04c), (430,0x359212807e02a00fe07103401700ac05101a80a4032005), (431,0x37afb23d64e9b82020eb06082a013007103081640a2005), (432,0x37afb23d6483ac1c00c103881840b2005), (433,0x1bd7d91eb241d60e006081840b2005), (434,0xa402020eb06c034019e0cd0648304150099049824410c04c), (435,0x37ae0fc05402000fa07a03881a00b805101a80a4032005), (436,0xdebec8f590290075830415007103081640a2005), (437,0x1bd7d3703ac1b00d006783341920c105c02c013208703f81780980290100044018008), (438,0x36fba6e09a04041d60c105c8264052005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 385 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2078f807b63d91ea0e5c70c3711a60d2868e33d19a8cc86443201830b4c5942c414189a840a1f30f787b83d61e60e686dc3621a40d1867833819a0cc860824811a08a04281f80dc06d03601ae0c8063030c1840bd04a024c0f807a03b01900be0350138098024005 else (if page<2 then 0x438a1910b885a42ca15107a83841ba0d90588103f51f5cf9e7cd3e21e98f4879a3cc1e2cf127693b11d78eac7513a81cb0e426ae34a1a18d0866333098d4c6863331618a8c4c6242e71698b4a5902af14409844b625a925892849221f90e8870427212908c824410 else 0x62eb11d846c2260cb0457fabf25f7ae256eeb615a9ab0d57eabc55baaad546a93547a9654aea535252915488a3e51728b5458a1250728353b89d34e8273d3969c54e1a6e93729b84cf26693149574a7a5392969424a0a4f12448fd47da3dd1ea8c945e22dd12487d)) else (if page<5 then (if page<4 then 0x7d0bdf9ec6f267923c89e3ef167723b75d74eb875b3acdd56eaa753ba99d06e75738b98dca4e39716b8a5c10e076f3b785b96dca6d1b675b0ad7b6bd35d9ad4d676ae3505a80d3d694b491a40d16684b40d9f8cf4678b3bd9c8cd16633311980cbf65f3269918c6d else 0x98e4c6e635319989cc1a5ff2f1935495e48923d918486e42f21190547f23f31f78fb47d63e51f18f847be3c31d98e045f22d31538a8450a26b10787543961c90e3871438619f0be85ec2be13509184842020fd06d835419e0c9056824c11e08703f81a4075fb8fdb) else (if page<6 then 0xa7c53de9ed4dca5c52c693b49ba3ed1e68b7435a1a50ba853428a13d096845421a0d506282d3fe9f6cf867b53d89ebcf5679f3c29e04efe77d3bd9de4eee75938f9c5ce1a70b37c9bdcdb26d73689aacd466a134f9a34cde667332998ccaa653328993cc9a64b31d else 0x14f9))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5182 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5182 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5182 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5182 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 53, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5182 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 373) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg373 : ∀ k : Fin 1, 5182 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 5241 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (373+k.val)-5182) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 374) : 5182 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5182) := by
  have h := origin1Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5182 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-5182) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5182+(i-5182)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-5182) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg374 : ∀ k : Fin 6, 5241 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 5306 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (374+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 380) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5306 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-5241) := by
  have h := origin2Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5306) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg380 : ∀ k : Fin 5, 5306 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 5370 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (380+k.val)-5306) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 385) : 5306 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5306) := by
  have h := origin3Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5306 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-5306) := by
  simpa only [show 5306+(i-5306)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-5306) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5370, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs374 : i < 374
  · by_cases hs373 : i < 373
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
  · by_cases hs380 : i < 380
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State4]
  by_cases h : i<5370
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5370 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5370) hj
    change Sat f (wantedMask (i-5370))
    rw [q]
    exact outGood f good _ hj
