import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x9002800c004, 0x65e01b00b505482801320920450048020004, 0x4401d60ce06402781240900280134024004, 0xd3702e815c0ac0490228024004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0xd402a005, 0x9382300580148080032005, 0xcdc046013005802080a4040005, 0x1a80a404a005, 0x148044012007, 0x148064012007, 0xf804401e007, 0x27804401e007, 0x1b806402e007, 0x4400600200088038018008, 0x4400a00300088038018008, 0x4400a00300100044018008, 0x4400a0030010004401c008, 0x8c01e40b00350100064028008, 0x4600b00380100064028008, 0x4600b0038010006402c008, 0x490090044014009, 0x1d600b, 0x13402200d, 0x4200d, 0xba00d, 0x11e00f, 0x32f19490490240024010, 0x19760490240024010, 0xcbb0240114010, 0x84032011, 0x104042011, 0x2080c4052011, 0x3880c4052011, 0x28813c092011, 0x388144092011, 0x28813c09a011, 0xcbb6524124012, 0x6c93592013, 0x9a01d007803801a80c8048014, 0xd4032015, 0x12a015, 0x12e017, 0x66e82000e106f03701b009204502180c0018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x5582aa0a0030010004101e00c0040019, 0x104042019, 0x1330990042019, 0x12700e4052019, 0x132019, 0xcdd65dc13c01e, 0x2ac14809382800fe04001fc0fa07902080c004001f, 0xa0020008203e01a80c0052020, 0x155050018008002080f8070020, 0x19ba04f0260082021, 0xcdc0278130021, 0x1b2307c03ac13c021, 0x4b2028, 0x364617007e03c01d60800280134060029, 0x388104062029, 0x2080e406a029, 0xbc02000fe0790338160070029, 0x1b2308083ac1c20c10280134082029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x5882a4112029, 0x7482a4112029, 0x54829c14a029, 0x5882a414a029, 0x5c010007103601a00a0030, 0x162031, 0x166033, 0xda03d01780b805a8290128034, 0xda03d01780b805a82c8128034, 0xcf383ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x1b23cf383ac1c20b505002000f206802c0100070035, 0x6c8c2020eb07083041000790340170070035, 0x1ac907e02000fe06c02e0158078035, 0x1f407a035, 0x3c81d40aa035, 0x3c81d40ca035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0x99016a035, 0xeb06002d8080036, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b829812c036, 0xcf383ac16c036, 0x3c81dc0ce037, 0x1b2307582000fa07903401600ae038, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x15509c008203d, 0x17e03f, 0x1b23d6489382000eb070830414009204881c00c0040, 0x2000f106082d41520a004c825810e040, 0x12c87002000f906082c0140040, 0x35959e70758300158040, 0x4e2040, 0x4081f40e2041, 0x4081f40f2041, 0x4081fc0fa041, 0x6082fc162041, 0x808304172041, 0x80830417a041, 0x80830417e041, 0x9c0182041, 0xd6569bc190048, 0xe603b01b80d0066832811804c, 0xd656a7419804c, 0x38814409e04d, 0x3e81c40da04d, 0xd656a7419c04e, 0x1a2051, 0xd6481680ac054, 0x3e81e40ea055, 0x3c81dc0ce057, 0x1ae057, 0x1b2059, 0x1b605b, 0x1ba05d, 0x6eaf53a0eb07083601a20cf06082800da060, 0x35920eb06882440e0060, 0x1babd6484001fe0eb06802640f8060, 0x1bab07883ac1c20d806802800f8060, 0x1bab08003ac1c20d806802800f8060, 0x6b242000ff07b03ac1ac0d406802800fc060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x1ac90f004001fe0e106c0340140060, 0xf004001c20de06e0340140060, 0xa401c2061, 0x36a5b2307303900cc064, 0x3e81e40ea065, 0x3f81e40ee067, 0xdd587f039810007d037019a0ca06202300e206d, 0x6c8c3e01000758340160070, 0xd9183c01d6070, 0x4081f40f2071, 0x4081fc0f2071, 0x4081fc0fa071, 0x1e2071, 0x4081f40f2075, 0x1ea075, 0x4081fc0f2077, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0x4081fc0fa079, 0xfe03f41f40f4076037017807c, 0x6eac3f8100075838418207c, 0x375610007d03c41dc0ec07403701a007c, 0x6eaf5921fc08003ac1ac07c, 0x6eac3f810007d03b01b807c, 0x6eac1f807c, 0xab01fa07d, 0xab052024e07c830417207e, 0xff04001fe0fa077037817c07e, 0xff04001fe0fa07b03b817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x9641fe07f, 0x202081, 0x10e8248114086, 0x1108248114086, 0x1128248114086, 0x1148248114086, 0x1188248114086, 0x6520114086, 0x31c0ae04f024011e086, 0x3ac1bc0d606a0254124086, 0xeb07083781b80d904d0264124086, 0x6401a00cf05802a4122087, 0x5b826412e087, 0x6601b00b70548280132087, 0x13809643300d80548280132087, 0x5b82a414e087, 0x6401a00b00500244118088, 0x6601b00a004c8258128088, 0x6601b00b80500264128088, 0x2ac15506601b00a9050026412c088, 0x6601b00b50548280132088, 0x6601ba0d806082a4132088, 0x548264122089, 0x5c82a4132089, 0x6482a4132089, 0x1d608b, 0x12a08d, 0x13608d, 0xe707281dc0de06d033c18c08e, 0x7381dc0de068033c19408e, 0x6c8c1f00eb0600278132090, 0x7401e00d10670330190090, 0x3300d805a82a4132091, 0x384142091, 0x6082c4152091, 0x7882c4152091, 0x70834419e091, 0x7883841a2091, 0x6c93592093, 0x6601b00b8050026412c094, 0xda03d01780b805a82c8148094, 0x2d4132095, 0x35416a095, 0x3641aa095, 0x1ba095, 0x6b827c132097, 0x35c18e097, 0x3641ae097, 0x37c1ae097, 0x384142099, 0x6082e4152099, 0x27012702e4152099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x7c83841b2099, 0x8901f40de06e036c19409a, 0x17a09b, 0x7781fc0df06d035819c09e, 0x7f830417e09f, 0x7f837c17e09f, 0x70837c19e09f, 0x70837c1ae09f, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x3841820a1, 0x4b20a8, 0x7883041620a9, 0x7883a41620a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x1ac907803ac1c20df06d83201820a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x7c02000f107703b01d00b0, 0x6082fc17a0b1, 0x9c42020b1, 0xd903ac16c0b3, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x30417a0b5, 0x7f830417e0b7, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0xff04001fe0fa07b03b81bc0be, 0x4e20c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x1c407203501900c5, 0x70834419e0c9, 0x7083641aa0c9, 0x7c83841b20c9, 0x1d60cb, 0x70834419e0cd, 0x3841ba0cd, 0x70837c1a20cf, 0x7883841a20cf, 0x7c02000f107703b01d00d0, 0x70837c1b20d1, 0x8083c41c20d1, 0xd6483681ac0d4, 0x1ae0d5, 0x7c83841b20d5, 0x3841ba0d5, 0x37c1b20d7, 0x7c83841b20d7, 0x1b60d7, 0x7f83841be0d7, 0x3dc1be0d7, 0x8083841be0d9, 0x8083e41c20d9, 0x7c83dc1ea0d9, 0x3841ba0db, 0x3f41c20dd, 0x8083e41e20e1, 0x8083fc1e20e1, 0x8083fc1fa0e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x37ae119, 0x37ae135, 0x37ae141, 0x37ae171, 0x37ae179, 0x44018f, 0x440191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a1b3, 0x4501b3, 0x4381b5, 0x4421b5, 0x44a1b5, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4401c1, 0x4621c1, 0x4381c5, 0x4481cb, 0x4381cd, 0x4401cf, 0x4401d1, 0x4401e1, 0x4481e1, 0x4401f1, 0x4521f1, 0x4381f5, 0x4401f9, 0x4601f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x43a1ff, 0x4401ff, 0x4481ff, 0x4601ff, 0x15509c04c824e, 0x4b224f, 0x9c44ca259, 0x4ce259, 0x522259, 0x55a259, 0x1560aa84e0264, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3591a9d, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x2aa12701e4072029, 0x155093838010006082c0132040, 0x6c8f5920eb070836413208003e81e40d0038, 0x353a0eb0708218098010, 0x6a744b20eb0708344132005, 0x359225908003e41e20eb0708340132087, 0x6a744b20eb0708264082005, 0x1a9d12c84041d60e106c02640e2005]
def ts : List Step := [⟨0xd4e89642020eb0708360132005,58,0x9e813400b602e005b00b50160012c02d0099004e00a4028006302ba015c022016702be02a004d806900a804840900102010802440b700f20184058c01400cf025204b8098816602c805880b0808b02b403680b580dc01d6002801e8007009e0558035016d0256049c0ab80aa⟩, ⟨0x6a744b21010758384132005,33,0x7c00f4023002a805600c401840220167013601fc07000df00fc05bc055012302480594095013102cc05900b10161007a013c0ab006a02da04ac0938157⟩, ⟨0x359225908003ac1c20d90680264100035,26,0x2080a80118020c02b016900c2048c0920165025404c40b301640116056803f016702ae04ac09380440136038001e8162⟩, ⟨0x359225908003ac1c20d906802640ea035,24,0x13e03b404880900126052805401510106016004b0125024c049c0b2016201d6022c0ad011e01be026c0700171⟩, ⟨0x1ac912c84001d60e106c8340132035,25,0xa8010c026004c806002e405c402201670136038006f00dd00fc04ac093813102cc05900b10157007a022c0ad00da⟩, ⟨0x13809643c20d8050026412408a,6,0x5b8136015805200a380eb⟩, ⟨0xd6489642000f607583841b00d005c026410207f,19,0x53405780fd02d803c404d00910138025006100cf025203ac042808b02b405900b100da⟩, ⟨0x353a2590758384132005,57,0xcc018e019c048016c012205280560077026e04d4029817501a0039c06c811a00fa01d4089010c022a047804000a80110021c044817400a8028c042817302e0034807d004f01b80558035016d02d60308095812702c6033c094816402c40584075815b02ae022c0ad00da⟩, ⟨0x1ac912c878033010007083601a0099,14,0x6000ba01a003640890115023c0354043808801d6022c0ad00da⟩, ⟨0x964172099,5,0x10101b8036c0758157⟩, ⟨0xd64e5df2922590fc06602000f407583841be0d806b82640fa041,34,0x11001d006e02fc01e009b00da00d805e00fe0150039c06c811a023204ac093815e02c004a001400cf025204bc0b3016402c403ac0ad815702b400f406d0178⟩, ⟨0x353a27112c84001d60e106c035c132035,62,0x6280020162035c06b00c1017e01d406800be02180354016817901f2028c02c809e02b0040403500f3024604980b18160025000a0096016602c80588075815b0116056801a80da000c00140990145029805380a580ab028602b40bc007902ee051c09a80ac000805d806781290184058408c0113⟩, ⟨0x1a9d12c84001d60e106c035c132035,51,0x32008600c5016200b407a80d701ac036402280460182034006480bd01a403e80ab017a023003cc09281260256049c0b0012801d6055c01e808b02b400d406d0132028a05180a48143015a05e00bb8147026a02b00020176019e04a40610161⟩, ⟨0xd6483841ba0d6,3,0x44808a811e⟩, ⟨0x220050018004401c008,3,0x680088013⟩, ⟨0x6b244b2100075836016a0a004c814009e004,31,0x5f40070023012203d40228046001602f40008125024c05780b00128025805980b2016201d600f40000028003004d40a480ac0008033c09480c2⟩, ⟨0x4400a004f01800a4022007,3,0x5f4007000b⟩, ⟨0x353a25907583841a207d0278104060004,30,0x35803e0104033800e816a02fe05780b00128019e04b0098016602c8058801e808b02b4001000300c2000000a00b08129003001e4051815b⟩, ⟨0xd4e89642000eb07083601ac099,43,0x740410022007e0600035015c01f405f803c010d005a05f0050012b024e058c0af0160025000a00b2016202b600f4045815a006a0368003014e015601e40bb8147026a02b00020176019e04a40610161⟩, ⟨0x6a744b210007583841b0099,38,0x5880c501ae035806c807801a005f806480d2009c05ec08c018100f205dc079812602c603ac06d0132026a05140a380ac028602b4002015f02ba00140bb00cf02c204a40610178⟩, ⟨0x1a9d12c83ac1c20d8068833c132050,49,0x690042020400900490032005c0118043003a01d40398091019a042c08381110030058c0b2812a02bc0580094012c026005980b20162007a022c0ad00da000c000c079802801fe03c80af815d000a05d80678161025203080550182⟩, ⟨0x19770e703ac1c20d0067804401e007,9,0xe6006c0318006801c024c04280b00128⟩, ⟨0xd91e5dc39c10107583841a00cf02800a4022007,16,0x20402440348023004405f40c2000b01e4058c094812c02cc05900af815d⟩, ⟨0xd4e89641d60e106c02640a0010,25,0x42020201a80ae00fa02d40004061012b024e05780b0012802c400a00678161025203ac0ad803d01b400100bb0182⟩, ⟨0xd4e89641d60e106c033c132050,18,0xc2818302c400f40000028003000140a280ac000805d80678161025203080c10186⟩, ⟨0x6a744b20eb0708360132050,28,0x20402440348023004405fc03c0187030c03c80b1812c02cc05900b1003d000000a000c015f02ba00140bb00cf02c204a40610182⟩, ⟨0x1a9dd3787303300eb07083601700a904c814409e011,15,0x30c05d807401820430039807500480098092810a02c604a406d0079⟩, ⟨0x6a744b20eb070836013204f,36,0x2040404048815c00ec03e80b50001031204ac093815e02c004a00b100eb02b6036800180f3005003fc079013501580510055800402ec033c0b08129018405e00c10188⟩, ⟨0x359225908083ac1b00d00500264020004,26,0x5c80c301ee02ec0ae00bf01f40074000812b024e05780b00128005003ac0ad8006026604d40560004019e04a40610178⟩, ⟨0x35939e712c84041d60e105a004401c008,27,0x148021801b013602440080103020400880108040020201a80ae004e01f404ac0938165025404b00b3016402c4056c01e80aa⟩, ⟨0x353a25907583841b0099,42,0x48802501e801cc0228046018202f40c601840016062c03c018a00f206200c1016302c403ac01e80da0000006000180f3005003fc0790135028a0524056000402be05740028176019e058409480c2⟩, ⟨0x1ac908083ac1c20d904c82180d0038,25,0x9d01c4025c05100b300c205a408d80aa024a049c098816602c805880a700ab019e04a4061007e02f8037804d80e0⟩, ⟨0x1a9d12c83ac1c2099,37,0xec02d00244034809200d805a4050018e0088059c04d80e001bc06340af814e0280057405580ac000a00100bb00f2018404ac0938163019e04a40b2016202c203ac0ab803d⟩, ⟨0x1ac9cf3e5244b2100075838410207d03c8160032008,29,0x20002800a800e804f00cc03a80ab006900d4024803600f20256049c0b1815e02c004a001400cf025204b40b3016402c4055c045815a⟩, ⟨0x37561fc08003ac1c207c,5,0x11f014202880928127⟩, ⟨0xd4e89642000f907583840e0004,36,0x2fe007403c004a0104043803c80f5021e03c40488125024c058c0af0160025004b00b3016402c403ac01e808b02b400180000028003005240560004019e058409480c2⟩, ⟨0xd4e89642000eb0708364102004,65,0xd101f0012008e80f601f802c803400fa014e029407800ea02ac0290054006900d402500358095032404480848117022802680c800f2024c04ac093816301d6056c0ab815a00fc05000a980ac027404e4057000c005c00180c7803d000000a000c015f02ba00140c8814e015600100678129018405900b10161⟩, ⟨0x353a25908003ac1c20dc06d83201880c104302000e2030,38,0x3a808f009200f8062007901c2022807800ea024e04280b1813002cc03ac045815a015a051c0560144014606440a700ab019e04a4061016402b602540218165025400f40b10161⟩, ⟨0x1a9d12c84001d60e106e036c1900c404001c4060004,26,0x18803200c801a4080819401e404ac0938163025e05980b2016202b600100170006031e057c0ae8005019e058409480c2⟩, ⟨0xd4e89642000f907583841b2004,37,0x68019401a400e803f004601280ca811202f804180c90109022e0450079012302c605780b00128005000f4003014001580508055800402be057400280cf02c204a40610193⟩, ⟨0x6a744b210007583841b2004,51,0x3f0053005d0150040402f008e02b802300278099011a016003100610088026c0cb01930322048c09201260256049c0b2812a026205980b2016202b601f80a980ac029c02ac0020034005c00180c7803d02ae057c0ae8005019e058409480c2⟩, ⟨0x353a25907583841b2004,62,0x2e004700ba0130015800f005801c4038006f002a0058080806a00660570027004f0132016004b806200c2011004d811c0154065c0af800c006804e80a7013e02ba00b805580ac000a000000300040184006009581270050033c094812d026205980b2016202c203ac0ad8157007a05640c7807e⟩, ⟨0x1b2308083ac1c20c103c8160070029,17,0x8c0082023405400a2020a0410091812402ca04a80308044026205980b200aa⟩, ⟨0x359225908083ac1c20d9,31,0x2a004701220118028802b0057009e0558080819900c401840220167013604700550123024804ac0938165025404c40b3016402c4055c01e807e⟩, ⟨0x1b2312704001f00eb070830013008003c8160052005,40,0x2be00c00348008007200f003280e5014c029c054008e02a402300a7005600b0013c0ab010101e4048c092012602c604a40b2812a025a04bc030809900c4059c0958127026205980b20044⟩, ⟨0x6c8c4e024e08003fc1d60e1060826010007e03c8160052005,28,0x1ca00ec05300a700100548018014e02be016002880fa009e01c80ab0126025a018404c806202ce04ac093813102cc059002200ea⟩, ⟨0xd9184001fe0f807b03ac1c20d906082000fc07903a810406a029,20,0x7e024001c003c00dc01940728110014c029c0a5015202a2053802c0126024e04bc0b30164⟩, ⟨0xd9183fc1f00eb06082fc13005802080d8052005,9,0x15f0012017401e00fc01c804b40b30164⟩, ⟨0x35939e712c870036c1b408003d81e80eb06d03641820be050021c06c034,14,0x6a004c0224012006c00e900b803ec07700b8009c0174075803d⟩, ⟨0x66e023009802c0104052005,3,0xc80048030⟩, ⟨0x1ac908003fc1ec0eb07083041780b80548260082021,20,0x1d205040658155003c040001780e801c800c801d0021024c049c0b001280050033c09480ea⟩, ⟨0x1ac9cf389641fe0eb07083641820be04382000f2034,40,0x33e017803f808c00f4023403d805f0322050409f813b029e05540aa0153014c048c092012602ca04a80cd009700c20264031016702ae04ac093807e026205980b20044007a058807500a9⟩, ⟨0x359225907f83e01d60e106c8260100005,61,0x8601a60464088004d014e03e009e0152027005400a7009e011a023002f019e01f80688058002e0010068407780fb009c057c0d0019d00d4067005480c2024604900930165025404b4075808b02b4025c030809900c4059c0958127026205980b2004401d4066c04d819a00fc00f40ab8162⟩, ⟨0xd64e9bf2ec2590f807783200fe07583841be0da06c82c013c08704001b00d0041,22,0x12801f00e6012405a0108007e038c0890090022c04400610163025204c00b3016402c403ac01e819a⟩]
def os : List (Nat × Nat) := [(367,0xd4e89642020eb0708360132005), (368,0x6a744b21010758384132005), (369,0x359225908003ac1c20d90680264100035), (370,0x359225908003ac1c20d906802640ea035), (371,0x1ac912c84001d60e106c8340132035), (372,0x13809643c20d8050026412408a), (373,0xd6489642000f607583841b00d005c026410207f), (374,0x353a2590758384132005), (375,0x1ac912c878033010007083601a0099), (376,0x964172099), (377,0xd64e5df2922590fc06602000f407583841be0d806b82640fa041), (378,0x353a27112c84001d60e106c035c132035), (379,0x1a9d12c84001d60e106c035c132035), (380,0xd6483841ba0d6), (381,0x220050018004401c008), (382,0x6b244b2100075836016a0a004c814009e004), (383,0x4400a004f01800a4022007), (384,0x353a25907583841a207d0278104060004), (385,0xd4e89642000eb07083601ac099), (386,0x6a744b210007583841b0099), (387,0x1a9d12c83ac1c20d8068833c132050), (388,0x19770e703ac1c20d0067804401e007), (389,0xd91e5dc39c10107583841a00cf02800a4022007), (390,0xd4e89641d60e106c02640a0010), (391,0xd4e89641d60e106c033c132050), (392,0x6a744b20eb0708360132050), (393,0x1a9dd3787303300eb07083601700a904c814409e011), (394,0x6a744b20eb070836013204f), (395,0x359225908083ac1b00d00500264020004), (396,0x35939e712c84041d60e105a004401c008), (397,0x353a25907583841b0099), (398,0x1ac908083ac1c20d904c82180d0038), (399,0x1a9d12c83ac1c2099), (400,0x1ac9cf3e5244b2100075838410207d03c8160032008), (401,0x37561fc08003ac1c207c), (402,0xd4e89642000f907583840e0004), (403,0xd4e89642000eb0708364102004), (404,0x353a25908003ac1c20dc06d83201880c104302000e2030), (405,0x1a9d12c84001d60e106e036c1900c404001c4060004), (406,0xd4e89642000f907583841b2004), (407,0x6a744b210007583841b2004), (408,0x353a25907583841b2004), (409,0x1b2308083ac1c20c103c8160070029), (410,0x359225908083ac1c20d9), (411,0x1b2312704001f00eb070830013008003c8160052005), (412,0x6c8c4e024e08003fc1d60e1060826010007e03c8160052005), (413,0xd9184001fe0f807b03ac1c20d906082000fc07903a810406a029), (414,0xd9183fc1f00eb06082fc13005802080d8052005), (415,0x35939e712c870036c1b408003d81e80eb06d03641820be050021c06c034), (416,0x66e023009802c0104052005), (417,0x1ac908003fc1ec0eb07083041780b80548260082021), (418,0x1ac9cf389641fe0eb07083641820be04382000f2034), (419,0x359225907f83e01d60e106c8260100005), (420,0xd64e9bf2ec2590f807783200fe07583841be0da06c82c013c08704001b00d0041)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2bc95ccad84d226812e08de458206101c7783a41cf0e6c72e3921c80e3c70c3661980c706102fa1770b4459e2cd1610b045782b51588a7453829912a09144822090d406283061820b505a02c015e0a404f827813609983341800b105500ac05402900b8050024003 else (if page<2 then 0x4cfa6212de96b4ada4fd2728ff46e23211868ad426a01900a8044011ff8fd67e83f21f58f987c63db1eb0f4e77c3921c80e3e71e38d9c08dce6e036f1b4cda26be35e1adcd606a73511a48d226903461a10cf6679332194cc545a82d39698b4859f2ce9630b0a57f else 0x61d30a184ec1e60cb061812bf35f62fad7bcbd05c72e35710b865c2ae0d704b815c02de16e0b5e5ae2d696aeb525a42cc965ab29593ac9563caf25772bb15d0ae4571ab7d58cac5560ab01576ab954ea9a14b0a4351ca835416a09503a7813b89d94ec274139a9ba)) else (if page<4 then 0x799bc5de2af087793bb1dd2ee276dbb31d90ec375e3a95d16e7f738b9c1cdee6e7333859c14e09702b80dbfedfe6f63785ba4dc66e1b705b7edab6d4b699b2cd956ca3609aded6d6b5357da94d486a2b48da42d10687b429a04cf5673b30d982ca365131f5894c49 else (if page<5 then 0x8ea474e3a51ce8e6c7323931c68d2c6923471a28cbc6462dd15b880c39e1750ad84a41e60ed07283741b20d705d82ac11608103e816c08a03901880bc03e01d00d805c02a000ffd7fdbfd9fdcfe97f3bf69fb0fd17e53f05f58fa77d0bdb9ec0f5f7af3d75eb8f4a else 0x4dbe6cd33b99ccc265912bf95ecade5672b0955caaa54d29794aca5252727b93c49da4eb27493649aa4c325e92ec9724b325892bc95a49f24b91f48ee473222910c83e4132028ff47aa3d31e5))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4792 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4792 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4792 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4792 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4792 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 39, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4792 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 359) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg359 : ∀ k : Fin 3, 4792 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 4852 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (359+k.val)-4792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 362) : 4792 ≤ seedRef (i) ∧ seedRef (i) < 4852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4792) := by
  have h := origin1Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4792 ≤ i) (hi : i < 4852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-4792) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4792+(i-4792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-4792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg362 : ∀ k : Fin 1, 4852 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 4916 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (362+k.val)-4852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 363) : 4852 ≤ seedRef (i) ∧ seedRef (i) < 4916 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4852) := by
  have h := origin2Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4852 ≤ i) (hi : i < 4916) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4852) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4852+(i-4852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg363 : ∀ k : Fin 4, 4916 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 4976 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (363+k.val)-4916) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 367) : 4916 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4916) := by
  have h := origin3Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4916 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4916) := by
  simpa only [show 4916+(i-4916)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4916) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4976, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs362 : i < 362
  · by_cases hs359 : i < 359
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
  · by_cases hs363 : i < 363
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
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4]
  by_cases h : i<4976
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4976 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4976) hj
    change Sat f (wantedMask (i-4976))
    rw [q]
    exact outGood f good _ hj
