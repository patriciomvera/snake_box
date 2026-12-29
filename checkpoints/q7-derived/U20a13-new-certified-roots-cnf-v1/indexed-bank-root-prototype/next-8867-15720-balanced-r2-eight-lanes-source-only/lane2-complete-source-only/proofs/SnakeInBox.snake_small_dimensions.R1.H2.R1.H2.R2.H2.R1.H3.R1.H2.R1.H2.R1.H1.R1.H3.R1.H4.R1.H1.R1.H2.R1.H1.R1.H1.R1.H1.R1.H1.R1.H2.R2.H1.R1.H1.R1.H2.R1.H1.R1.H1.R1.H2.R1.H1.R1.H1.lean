import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x9002800c004, 0xd3702e815c0ac0490228024004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0xe005, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0x1bd703281600a004900a0030010005, 0x6d4b5920e607201a00b40580280124010005, 0x148044012005, 0x148064012005, 0x2480a4012005, 0x4401a005, 0x13401a005, 0x6402a005, 0xd402a005, 0xcdc04600ae0410148080032005, 0x9382300580148080032005, 0x1a80a404a005, 0x37ae04d02480d4052005, 0x3647a6e09a03f41ea0eb03c0104052005, 0x26812408a005, 0x32812408a005, 0x2a813408a005, 0xa603300e206502e014009a005, 0x1b23d3783ac1c20d104881e40e2005, 0x116831814c096047022010e006, 0x2480a4012007, 0xa401a00b00500278124052007, 0x27812408e007, 0x4400a00300100044018008, 0x4600b003800c8058028008, 0x9401a00700300148098048008, 0xa4019c0a004f0248110052008, 0x5200d00500248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x1d600b, 0x1acad4e853019806c02e014008800c, 0xa603300d805c028013409400c, 0x4200d, 0x19760490240024010, 0xcbb0240114010, 0x84032011, 0x288134092011, 0x28813c092011, 0x122011, 0xcbb6524124012, 0x6c93592013, 0x9a01d007803801a80c8048014, 0x9a02d00e803c01c00d4048014, 0x42015, 0x3b80dc066017, 0x1dc0ae017, 0x12e017, 0x19ba04f026003c018, 0x7583841a209804881f40e2018, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x8403e019, 0x1330990042019, 0x12700e4052019, 0x2c8154092019, 0x2c815c092019, 0x3c81640aa019, 0x3c81640ae019, 0x6f5c0f405e02e016c09401a, 0x16c07601b, 0x19e07f838417c09f04b024410e01e, 0xcf03fc14009f04d025811c01e, 0x2ac1550a4049c140060020009804101f00f006a020, 0x7a021, 0x19ba04f0260082021, 0xeb04f0260120021, 0xeb0600278130021, 0xcdc0278130021, 0x1b2307c03ac13c021, 0x142021, 0x6f5c0ec06e034019c08c026, 0x964062027, 0x19c08e027, 0x4b2028, 0x3880c405a029, 0x3880c405e029, 0x364617007e03c01d60800280134060029, 0x388104062029, 0x5481a4062029, 0x2080e406a029, 0xbc02000fe0790338160070029, 0xb802000e206e0340134082029, 0xb801f40e206c0338140082029, 0x348194092029, 0x34819c092029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x5882a4112029, 0x5882a414e029, 0x5c82c4152029, 0x7482c4152029, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x3e81c40da02d, 0xb802000f2071037013c092030, 0x5c00e206e03601a00a0030, 0x5c010007103701a00a0030, 0x1b2307582000fe07d03881a00a0030, 0x5c010007103701b00d0030, 0x162031, 0xd3703ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x1ac907e02000fe06c02e0158078035, 0x10407a035, 0x1f407a035, 0xbe03f010007d03881940b8035, 0x3c81d40ca035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0x7a82d4166035, 0xeb06002d8080036, 0xdb03d817c0b805b829812c036, 0xcf383ac16c036, 0xd3703ac16c036, 0x3f81e40ee037, 0x364617807c03ac10007f03681a00b0038, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x3595a4106002e808003a, 0x3f81ec0b603b, 0x3f81f40f603b, 0xbe03f010007d03a01c409a03c, 0xbe03f010007d03d01c409a03c, 0x1f408203d, 0x1b23d6489382000eb070830414009204881c00c0040, 0xe004001820b50548280122040, 0xe004001820bc05c02c0140040, 0x1c007f83f41820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x6082fc162041, 0x328134092045, 0x368134096045, 0x1d40ca045, 0x18a045, 0x5380dc05e028013c094046, 0x33813c092047, 0x33815c09e047, 0x1640ae047, 0x5600f006002c81580a8048, 0xd6569bc190048, 0x28813c09a049, 0x38814409a049, 0x38814409e049, 0x6b241d60d104881a40c0049, 0x2d813c09a04b, 0xd4e83ac1c20d0048821c09c04c, 0xd4e84001d60e106c02440c004c, 0x6a742000eb07082440f804c, 0xeb06e034019a0a0048823811004c, 0x3b01c20dc06683281820a9050024812204c, 0xfd075834019a0b0050024812204c, 0x6a743980eb070834012204c, 0xd656a7419804c, 0x38814409e04d, 0xeb068817409e04d, 0x3881b40a204d, 0x1ac902e81640ac04d, 0x1f40ba04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0x3880e4068832018a04d, 0x96419a04d, 0xd4e87381fe0eb070824410e04e, 0xd656a7419c04e, 0x3881bc0a204f, 0x3f817c0b604f, 0x3881bc0ce04f, 0x3f81c40de04f, 0x5c010007103701b00d0050, 0x1a2051, 0xd6481680ac054, 0x2e807c03c01d40c8054, 0x1d40b2055, 0x3c81d40ca055, 0x1dc0b2057, 0x3f81e40ee057, 0x4081e40ea059, 0x1b2059, 0x1b605b, 0x1a9d08003ac1b00d005002440fa05d, 0x1be05f, 0x6c8f59210007583841b00c104902440e0060, 0x35920eb06882440e0060, 0x1bab07883ac1c20d806802800f8060, 0x1bab07f83ac1c20d806802800f8060, 0x1bab08003ac1c20d806802800f8060, 0xf004001c20dc06b8340140060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0x1e007f83f41c20de06e0340140060, 0xf004001c20de06e0340140060, 0xf004001c20de06e0360140060, 0xa401c2061, 0x36a5b2307303900cc064, 0x3e81e40ea065, 0x3f81c40de067, 0x3f81e40ee067, 0x6c8c3e01000758340160070, 0xd9183c01d6070, 0x4081f40f2071, 0x4081fc0f2071, 0xdd5e79c1d60c104302040f2071, 0xdd587f01d60e106082040f2071, 0x4081fc0fa071, 0x1e2071, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0x4081fc0fa079, 0xfe03f41f40f4076037017807c, 0xfe04001fa0fa076037017807c, 0x6eac3f8100075838418207c, 0x375610007d03c41dc0ec07403701a007c, 0x6eac1f807c, 0xab01fa07d, 0xff04001fe0fa07b03b817c07e, 0x6eac1fc07e, 0x202081, 0x10e8248114086, 0x1108248114086, 0x6520114086, 0x548244112087, 0xeb068033c1920b0050024411c087, 0x4f824411e087, 0x67824411e087, 0x25c11e087, 0x31c11e087, 0x6401a00cf05802a4122087, 0x7381d60d00678324122087, 0x5b82a414e087, 0x6401a00a00488238118088, 0x6401a00b00500244118088, 0x3200d0058024411c088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x1d608b, 0x13608d, 0x31c0ce057027812008f, 0x7341a00cd0580280124091, 0x384142091, 0x6082c4152091, 0x7882c4152091, 0x708344192091, 0x70834419a091, 0x70834419e091, 0x6c93592093, 0x8941e80dc06c0354188094, 0x35416a095, 0x13306d817c0b805b82c814c096, 0x32c0d605b0278130097, 0x8841f40de06e036c19409a, 0x8c01f40de06e036c19409a, 0x36c13e09b, 0x6f81fc0c005f82e815c09e, 0x6082fc16e09f, 0x7f82fc16e09f, 0x7f830417e09f, 0x7f837c17e09f, 0x70837c1b609f, 0x3841820a1, 0x4b20a8, 0x7883041620a9, 0x7883a41620a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x1ac907803ac1c20df06d83201820a9, 0x1d60ad, 0x1d60af, 0x4ca0b4, 0x30417a0b5, 0x7e83d41aa0b5, 0x7f830417e0b7, 0x1d60bb, 0x1560aa81fa0bd, 0x4e20c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x1c407203301900c5, 0x38c0e606b03381900c7, 0x7083641a20c9, 0x7083641aa0c9, 0x7c83841b20c9, 0x1d60cb, 0x70834419e0cd, 0x1ac9070837c1a80cf, 0x7f83841be0cf, 0xd6483681ac0d4, 0x7c83841b20d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x7f83841be0db, 0x3f41c20dd, 0x8083fc1c20df, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x8083f41f20e1, 0x8083fc1f20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x410159, 0x37ae171, 0x412175, 0x37ae179, 0x37ae17d, 0x43a18f, 0x452191, 0x43a197, 0x43a19f, 0x44a1b5, 0x43a1b7, 0x4621b7, 0x43a1bf, 0x4401c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x43a1c7, 0x44a1c9, 0x4381cd, 0x4481cd, 0x4521cd, 0x45a1cd, 0x43a1cf, 0x4401cf, 0x43a1df, 0x4381e1, 0x4401e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4381f1, 0x4521f1, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x4601ff, 0x15509c04c824e, 0x4b224f, 0x4ce259, 0x522259, 0x55a259, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3591a9d, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x2aa12701e4072029, 0xd3783c41d60e106881e40d0005, 0xd6487381d60e106a034019e087, 0xd6481f40ba056, 0xe403601a00c90630310152087, 0x8841d60d4068033419004c, 0x353ba6fcbb03ac1c20d102400a404001f, 0x353a0eb0708218098010, 0x36479e7075830010007f0388140070029, 0x1a9d12c83ac1c20d106602800e20680338124018005, 0x353a25907583841a20700340040018005, 0x6a744b20eb04001c40a004f0268104018005, 0x1b2308083ac1c2071028013c082029, 0x1ac912c84041d60e106c034014007c03881bc09a005, 0x359225908083ac1c20d806802800fe0710280134060005, 0xd6483841ba0d6, 0x1a9d12c83ac1c2099, 0x37561fc08003ac1c207c, 0x353a25907583841b2004, 0x359225908083ac1c20d9, 0x1b2312704001f00eb070830013008003c8160052005, 0x35939e712c870036c1b408003d81e80eb06d03641820be050021c06c034, 0x66e023009802c0104052005, 0x359225907f83e01d60e106c8260100005, 0xd64e9bf2ec2590f807783200fe07583841be0da06c82c013c08704001b00d0041]
def ts : List Step := [⟨0x6a744b20f807583841b2080,85,0x240018064805e00d1034800e001d8012009c025008901a100f605140c181a2011e05840b8817402b0056c077016c02b803140c0817a02f205e00bb8175027202f403780e701d2030003a809701aa0350061005a00fc01f407601a3022e068007080e00102020007f8140028206100a3018a029004240a3814b029e05540c581890300034c0bf819c018806780cf818c02fa05240a2006001c6014c0c38186⟩, ⟨0xd9184001d60e1054826010207902c0104052005,22,0x8d00e801b006340ba014502f004e40c180d9033a03a40d10090012605080a181440296062c0c48060⟩, ⟨0x35939e708003ac1c20d906802f01700b105482601020790300100052006,42,0x96001b021a04b808081230268045409c013301180334068016102e205900ac8157027203b00bd017902ea03a406d80dd01b4037006c810400c4018408c811f028206240c38117011a04780c40147⟩, ⟨0x1ac9cf384001d60e106c83401780b805482601020790300100052006,15,0x36006e817402ec05800af808b034e06240c38117011a04780c40147⟩, ⟨0x6a773ce25907c03ac1c20d9,50,0x4d00b601a804c400b80ab0048009400a000c013c04b405e01a8023804840468145023c05000a08188028e06280a4014f03160624069817f000a0180037812002f8023c0d301a501c6067c0cf00c40338014c08c0187030c05240a2017d⟩, ⟨0x6a744b20f807583841b20d1,53,0x15a008c04500ba808e01d8067400d00db01b40658030003d01e000c007f8029009a00dc010000b03180040037817c011e06980d280e3033e04600a48144005400b000900c4033c05f4029814b031606240c3803c033800c40c10183035204240c30147⟩, ⟨0x6b244b210007583841820a004882040f2040,18,0xbb015f01ba02240450109028e06240c3811801a605fc090017c011e05240a2017d⟩, ⟨0x36461fd07583401520a004f825812208e04402040f201e,13,0xec01b6011c06c8100020a03e807e015802b405e00ba8189⟩, ⟨0x353a25907c03ac1c20d9,69,0x15d02f601e8075811b01f2044c03c80ec006a0384072003200fe067403b81ac035606a807980f1005400dc016004d0092013c078003d004000480058030007806080c181a90020004c090006f02f8023c0d301a500c0063007180ff028605240a200310212051c0a5814d02aa062c0c48187023005f4029819c018806780cf8186⟩, ⟨0x10007583841bc0dc06d834015209804882200c0021,13,0x104009803ec088010002b004380b8016e01a205100980103⟩, ⟨0x1ac907583841a209804881f40c0018,2,0x1c80c9⟩, ⟨0xd4e83ac1c20d0048821c0e205a02c0124052005,12,0x1480280050800900be05000a0818a0290061c0c3000c⟩, ⟨0x6b2449c10007583841b80db064026012006002c00a4032005,37,0xd400bc0020004809e01780514068818302dc0608087002a022c0440016004b0052013c009000b001e05000a08144026006200c50148006204240a3814b031606240c380c5⟩, ⟨0xd6484001d60e106e036c13009003001600920290108030010005,23,0x2f0068800902dc017808700d4022c0440003804b0068013c0a00141028804c00c50148031606240c380c5⟩, ⟨0x359225907581680b00500248080022005,15,0x16000f8009028005040c501480294062c0c48187023000340050053⟩, ⟨0x353a25907583841b2090,42,0xc7016b032202ac05b002d005c02f00d981b2013c0514005000d01e0060c015803a007800ec0d880ff0310051c0c2014602fa014c069817f033803100cf019f025e066c0628134026c04d40d68186⟩, ⟨0x1a9d0fe84001d60e106802c012205a02c0124052005,11,0x3600d8018701dc05d40848186028e03fc0ba0178⟩, ⟨0x6a744b20eb07083640f8049,36,0x12028805e01b5020804980c0806f002800300a00141029205100c50148031604600c0005301a605fc062019e018a04d009b0135035a06740c48187014c06d00cf8186⟩, ⟨0x353a25907583841b207c,33,0x8a0240023801f0012034400f00c18145013c06d80b0817a033a06200a3814b031606240c3811802fa014c0bf019c018806780cf8186025e06b408181b4⟩, ⟨0x69b84cc24e08c04001d60e106e036c1520980488160052005,17,0x161021e022808b011002400134047003e0024068801e0183028a05100980103⟩, ⟨0xd4e83ac1c20dc06082a412204c,9,0xa8015605080980188021206180a38103⟩, ⟨0x6b244cc26408003ac1c20dc06d82a413009103e8180082021,11,0x3c40d700f0022c06bc01d004a007c03fc0c20146⟩, ⟨0x353a25907583841b20c1,61,0xd400ba0088004809f016c06380b5017301b006c007801af007400480dd008f030201bc00b00140372041007f8140028205240a2018a0290053c0c000d302fe03140db800c013c06e00da0134026a066c09b019f018806700bf017d0230052c0c58189030e06180c40147025e06b40cf0053⟩, ⟨0x1a9d12c83ac1c20d9,43,0x41408100d9015406c0083819301560050037817c024c06ec04f01b8020600bc0da00c50268066c0978136026a06b40cf819e018805240a201880212051c0a5818b0312061c0c3011802fa014c0bf019c⟩, ⟨0x39019006c03401920c4054824410e029,6,0x7e00f600c8064007e80f1⟩, ⟨0xd6484001d60e106e036014009803881800a004f026812406a029,36,0x172026406a00a3018e025405e80d200460104020016e003c007400e003a01de00000020002002803fc0a00141004c00c40848147029e05440c5818900be06280a40187⟩, ⟨0x1babd3704001d60e106e03601980b505482440e206803381800b805002781340940380148090018008,21,0x8a011c015c01080520132031c069016102e205e80bc819d016400a00a6015002a2062c08180b9⟩, ⟨0x6f5c0dc06803381640ae026,3,0x14004e00c1⟩, ⟨0x353a25908003ac1c20dc06882d4122035,63,0xd802800200136070002880bd00d2028c04b01bf0030001805c800b007e035001e0019001c004000981830002051404f01be015a017c05b00c90210041805e011e023e049007f8140028206200c50148006204240a3814b02a0054c0c58189030e061808c017d00a6067008180b4014a034c0bf81bc⟩, ⟨0xd4e872038019008003ac1b00d006602d41520a0048821c0fa0710280134090029,25,0x8e013c02280de805c013003500138019028005040c40147031405200a80153031606240c38186018c003800100b2⟩, ⟨0xd4e89642000eb07083701a00b504881c409003c,46,0x70008602140378095810b01d803e00c700b5016c02b00e10140031005580c5811800a602d005280ea019806240c3818002c403bc0b70109030c051c07f816a02da05940b7815802e005840b900cf020606f0069817f⟩, ⟨0x1a9d12c84001d60e106e02d4122035,28,0x20a036006c81c3002800080ba00ef02e005b803980cf0198070407f8109028e062c0c48187030c04600298103014a034c0bf81bc⟩, ⟨0x6a744b210007583841b80d005802440e2041,31,0x2d807b80ac02b003bc02b017002dc024407500cf019803fc0c40109028e054c0c58189030e061808c018002060294069817f0378037c02b8053⟩, ⟨0xd4e89642000eb0708370122035,65,0x15402a402f804e80110122030c05f803e032e00cc0d1003c003200380080013030600040a2809e037c02b405b0108020c02f00e28104019001c802c8126011e060409001c40168029408f011f024803fc0a48144031000c40848147029605340a8018b0312061c0c301180300014c0bf00d302fe06700de0103⟩, ⟨0x1ac908083f41d60e106882440e2040,15,0x60800181830034023404700e3025204f808f00ff0310061c0848147⟩, ⟨0x1a9d08083ac1c20d104881c406a029,28,0x172035005d8074016403a40e380ad033002ac05b0107021002f00a001410310051c0a9815603160624076805f031405200c38186⟩, ⟨0x6c8c1f80eb04001f40e2068028013c09a035,14,0x5c80d4017601d005900b0028005040c5014802a605580c58189⟩, ⟨0x6a744b20eb070837012207d038814009e035,30,0x76013a00d603380368170020405a005500ab0392062008481470312034c0bf81bc020603b402f818a0290061c0c301c8038c014c0750180⟩, ⟨0x353a25907583841b809103e81c409e035,58,0x240066011c03b004f00670274013007f006c019c03cc07b006400da05c00b280a7020405a00b380f1015406e40c980ab014202dc05601ca029205100c40109028e05380a9818b031204600c0017d01a605fc0ce01bc005e040c076805f031405200c38186039007180298073⟩, ⟨0x6a741d60e1068024409c04c,3,0x2900c9802f⟩, ⟨0x1a9d12c83ac1c20dc04881f40e2035,45,0x65030a015402a008300d8016c04280d601d804a009f80e201a801d803a0087010c02c805801cc039601cc075011e023e04900a001410310051c0a98156031606240c000ed00be06280a40187030c07200e30053⟩, ⟨0xd6483ac1a00cf060028012207102680d4062029,22,0x4f00f201e800500780003006006080c1808d011c015c036811e01fe06200188109028e062c0c48187⟩, ⟨0x1ac912c84041d60e106c034014007c0388134060005,17,0xae00d806680cc8153031603b402f818a0290014c07600cb01a605fc0c48187⟩, ⟨0x1a9d12c83ac1c20dc04881c409c035,39,0x48809900e5019c05d40b700ee01de00080e781ce039802d807f8142031004240a380d302fe06f008181c800a604940c0012002f8049809480e9039a06240c38186038c05240a2017d⟩, ⟨0xd6483e01d60c004c02000fe0710278134070029,37,0x440170011404200a3010602bc05e818500860108032803c00fc015402a0183017601a80ca005b0158047808f81240310051c0a981550316062402f818a0290061c07180ba⟩, ⟨0xd4e89641d60e106e02440e2035,76,0xf8043004f007000f0044407f007701ca03cc07a80f600d005e40b2815e02b8029c031006400c601b40b4816702cc03c405480aa032602ac0e880ba03a004800be018c024c038c0760129024a04f806580e9039a072002f811f024805080a48144031006280a40109028e054c0aa818b0312061c0c30118030005f4029817e01a605fc0ce01bc005e040c07681c6⟩, ⟨0x6a744b20eb0708370122035,48,0x20402a805580b101a801c40c780d701820208040007600c0063007600e300e6041409e813c0276032806480d903a403b40e30140028205240a2018803140520084814702aa062c0c48187030c04600be805301a605fc0de0103⟩, ⟨0xd6483ac1c20d806082440e0060,6,0x9380c801b2061c0848147⟩, ⟨0x1ac908083ac1c20c10388134082029,23,0x35404300d40110035807600e901c6016c0950129025003b40a0014102a605580c5818900be06280a40187⟩, ⟨0xd9183f01d60710280134082029,8,0x122015807481530316062406f8057⟩, ⟨0x353a25907583841b8091,71,0x42c0850134002a01b809b809e01d80654048009201a8065c08e8019001c0348059800202e2058c077017902ee05d407300ea024a075805680b60210041805e01c503aa017c06f81d4016806e40820126011e060403781d301fe05000a08142029205100c4018a029004240a3814d02a0062c0c48187030c04600c0005301a605fc0de0103⟩]
def os : List (Nat × Nat) := [(421,0x6a744b20f807583841b2080), (422,0xd9184001d60e1054826010207902c0104052005), (423,0x35939e708003ac1c20d906802f01700b105482601020790300100052006), (424,0x1ac9cf384001d60e106c83401780b805482601020790300100052006), (425,0x6a773ce25907c03ac1c20d9), (426,0x6a744b20f807583841b20d1), (427,0x6b244b210007583841820a004882040f2040), (428,0x36461fd07583401520a004f825812208e04402040f201e), (429,0x353a25907c03ac1c20d9), (430,0x10007583841bc0dc06d834015209804882200c0021), (431,0x1ac907583841a209804881f40c0018), (432,0xd4e83ac1c20d0048821c0e205a02c0124052005), (433,0x6b2449c10007583841b80db064026012006002c00a4032005), (434,0xd6484001d60e106e036c13009003001600920290108030010005), (435,0x359225907581680b00500248080022005), (436,0x353a25907583841b2090), (437,0x1a9d0fe84001d60e106802c012205a02c0124052005), (438,0x6a744b20eb07083640f8049), (439,0x353a25907583841b207c), (440,0x69b84cc24e08c04001d60e106e036c1520980488160052005), (441,0xd4e83ac1c20dc06082a412204c), (442,0x6b244cc26408003ac1c20dc06d82a413009103e8180082021), (443,0x353a25907583841b20c1), (444,0x1a9d12c83ac1c20d9), (445,0x39019006c03401920c4054824410e029), (446,0xd6484001d60e106e036014009803881800a004f026812406a029), (447,0x1babd3704001d60e106e03601980b505482440e206803381800b805002781340940380148090018008), (448,0x6f5c0dc06803381640ae026), (449,0x353a25908003ac1c20dc06882d4122035), (450,0xd4e872038019008003ac1b00d006602d41520a0048821c0fa0710280134090029), (451,0xd4e89642000eb07083701a00b504881c409003c), (452,0x1a9d12c84001d60e106e02d4122035), (453,0x6a744b210007583841b80d005802440e2041), (454,0xd4e89642000eb0708370122035), (455,0x1ac908083f41d60e106882440e2040), (456,0x1a9d08083ac1c20d104881c406a029), (457,0x6c8c1f80eb04001f40e2068028013c09a035), (458,0x6a744b20eb070837012207d038814009e035), (459,0x353a25907583841b809103e81c409e035), (460,0x6a741d60e1068024409c04c), (461,0x1a9d12c83ac1c20dc04881f40e2035), (462,0xd6483ac1a00cf060028012207102680d4062029), (463,0x1ac912c84041d60e106c034014007c0388134060005), (464,0x1a9d12c83ac1c20dc04881c409c035), (465,0xd6483e01d60c004c02000fe0710278134070029), (466,0xd4e89641d60e106e02440e2035), (467,0x6a744b20eb0708370122035), (468,0xd6483ac1c20d806082440e0060), (469,0x1ac908083ac1c20c10388134082029), (470,0xd9183f01d60710280134082029), (471,0x353a25907583841b8091)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 421 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1d20e7872a3921c80e3c7123691b30d906b43201868c205f42ee16d8b345982b51588a7448a23811b08243461a00cd866431c1750b4055c2ac13909284101fe0f407983c41ba0db06682c415e0aa05401ec0ee067031817c0b204201d80e005802b01500a402e003 else (if page<2 then 0x38f1c74e086e83739b80da66cd35f1af0d6e6b33539a94d446903461a14ca662f31618acc526222f49738b805af2d716acb4859f2ce9644b2058e2c69614afe57c2bc95ccae256f2b6148ca3450b26993489a04ce26612e096246a1ff0fcc7ac3cb1db0ed075c3ad else 0x4a8a52927e93948a243d21890948223fd1f68f247323711b68d946a233d1928c8461a2dd1668b2450a27513088643ca19d0a8852428213508683a41c20bd052828413a0650247fe3f41f94fc87e33eb1f3cf987c83e19ef0f587793b21d8cea87503a01c90e4071f)) else (if page<5 then (if page<4 then 0x63eb0c585ec0e604b0197e6bd25e82f09778bbb5dc2ed574cb865c0ae016f0b5e5ad2d21664b27592ac8163caf25772bb15d0ae35632b15588ac3560ab01576ab953429914b0a4351ca83d41aa0c503a81940a9dc4eda7653a09cf4e5a6e533e9884c2a5b92ca957 else 0x822410e08103f81f40d605b025807402dffaff67f0bf71f94fc17d63e9df46f877b6bd81ebef5e7aebd71e92f337843be5de4eec75e3a95cfee7173839bdcdce6670b381dbfedfe6fdb7e9bd0ddb6eab745b00d756b53549a8ad2168fb46da20d0f68533e5988ca3) else (if page<6 then 0x93b49d64d926a930c96e4b525992c495e4ad23b91c4896449223911488644121a904c82240d205902480a3f11f08f647ae3d31e78f2c77a3af1d28e746a23391998c845f22dd15d8adc4c625312288a44061cf0d485d42b612907983b41ca0e306e83641ae0bb055 else 0x13a59d24e8674139c9cdce667253909becdae6c734299fccda64f313984cc065ff2fd97e4bea5d32bd95bcace5612ab9554a9a53d29794aca4e4f7278))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4792 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 12, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 4792 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 396) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg396 : ∀ k : Fin 2, 4792 ≤ seedRef (396+k.val) ∧ seedRef (396+k.val) < 4852 ∧ seedMask (396+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (396+k.val)-4792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 396 ≤ i) (hi : i < 398) : 4792 ≤ seedRef (i) ∧ seedRef (i) < 4852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4792) := by
  have h := origin1Pg396 ⟨i-396,by omega⟩
  rw [show 396+(i-396)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4792 ≤ i) (hi : i < 4852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-4792) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4792+(i-4792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-4792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg398 : ∀ k : Fin 8, 4852 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 4916 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (398+k.val)-4852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 406) : 4852 ≤ seedRef (i) ∧ seedRef (i) < 4916 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4852) := by
  have h := origin2Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4852 ≤ i) (hi : i < 4916) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4852) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4852+(i-4852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg406 : ∀ k : Fin 5, 4916 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 4976 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (406+k.val)-4916) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 411) : 4916 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4916) := by
  have h := origin3Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4916 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4916) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4916+(i-4916)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4916) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg411 : ∀ k : Fin 10, 4976 ≤ seedRef (411+k.val) ∧ seedRef (411+k.val) < 5030 ∧ seedMask (411+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (411+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 411 ≤ i) (hi : i < 421) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5030 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4976) := by
  have h := origin4Pg411 ⟨i-411,by omega⟩
  rw [show 411+(i-411)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5030) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4976) := by
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5030, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs398 : i < 398
  · by_cases hs396 : i < 396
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
  · by_cases hs406 : i < 406
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs411 : i < 411
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5]
  by_cases h : i<5030
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5030 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5030) hj
    change Sat f (wantedMask (i-5030))
    rw [q]
    exact outGood f good _ hj
