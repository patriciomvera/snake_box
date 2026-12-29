import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xcbb0248114004, 0xe005, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0x6f5c0880350148030010005, 0x148044012005, 0x94012005, 0x13401a005, 0x364611007582a00f207102800a4022005, 0xd402a005, 0x1680a404a005, 0x1a80a404a005, 0x9402a00d003801800a404c005, 0x1b2307582a00fa07703a01c40d003801a80c0052005, 0x37ae04d02480d4052005, 0xd9183ac0e20580278124052005, 0x36fba6e09a04041d60c105c8264052005, 0x36460eb06601f40e20500268104060005, 0x6c8c1d608003f81e40e807102680e006a005, 0x26812408a005, 0x3591a6d066032008a005, 0x53019807d0388134092005, 0x37ae07d03c8154092005, 0xa603300e206502e014009a005, 0xdebeb201d60c906082a013209004381c40a2005, 0x32ec0900090040014006, 0x4400a00300088038018008, 0x9402a00d003801800a4048008, 0x12805401a00ce03701a80a4048008, 0x5200d00500248118088008, 0x35380eb0640248120009, 0x1d600b, 0x6f5c0d803c01800b404800c, 0xa603300d805c028013408800c, 0x4200d, 0x11e00f, 0xcbb0240114010, 0x8403e011, 0x104042011, 0x1550990042011, 0x2080c4052011, 0x3880c4052011, 0x3880c405a011, 0x3880c405e011, 0x288134092011, 0x388144092011, 0x38814409a011, 0x38814409e011, 0xcbb6524124012, 0x32ec013, 0x9a01d007803801a80c8048014, 0x42015, 0x359027007583701b00d0048821c098018, 0x132019, 0xcf037817c0a004f825811c01e, 0x49e01e, 0xa0020008203e01e00e0060020, 0x3e01d60a8048810407c020, 0x608104062021, 0x7a021, 0xeb0700278082021, 0xba021, 0x19b804f0240114021, 0x1b2307c03ac13c021, 0x5a80e406a025, 0x5a81d406a025, 0x1b2307582000f206802c00e006a027, 0x19e60cc82f81740b805b82c012c08804380d806a028, 0xe806c02dc1600a904c822010e028, 0x22507583a01700b405802a410e028, 0xd403a01700a90530290110028, 0xd403a01700b00548290110028, 0x6798150028, 0x4b2028, 0x3880c405a029, 0x3880c405e029, 0x37afb23d6409c01fa0eb0668324140099048821c0fa0710370130060029, 0x5481a4062029, 0x3c80e406a029, 0xbc02000fe0790338160070029, 0x3c8104072029, 0x36462ac14809c04b00eb06683241320910438130072029, 0xb801e40e206e0340134082029, 0x1b2307581a4092029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x1a1405702b005c02c, 0xd3702e815c0ac03f80fc06e02c, 0x34dc0eb03f810407e02c, 0x3e81b409a02d, 0x3e81c40da02d, 0xb802000f2071033814009e030, 0x1b2307582000fa079038814009e030, 0x5c0100071036019c0a0030, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x364610107c83ac18208003881a00a0030, 0x5c010007103701b00a0030, 0x60810407e031, 0x162031, 0x166033, 0x34dc0ba05a02b8158034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x1f407a035, 0x1bd7cbb08741240900450194092035, 0x3e81d40aa035, 0xbe03f010007d03881940b8035, 0x3e81d40ca035, 0x3e81e40ea035, 0x7a82d414a035, 0x7a82d4166035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3f81dc0ce037, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0xd37690417403a, 0x3f81f40f603b, 0xbe03f010007d03a01c409a03c, 0xbe03f010007d03d01c409a03c, 0x1f408203d, 0x1bab0bf04041f20c103b01b80bc03e, 0xe0030417c0bc05c02c0140040, 0x4e2040, 0x37ae0f80758380150071030014009a041, 0x1dc0ce047, 0xd4e69b4190048, 0x38814409a049, 0x1b2307581c40d2049, 0x1b2307581e40d2049, 0x192049, 0x35900eb06803341900c1054824812204c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0xb801fc0fa07103701a00a004d, 0x3e81c40da04d, 0x99019a04d, 0xd646a6c19c04e, 0x3f817c0ae04f, 0x3f817c0b604f, 0x3881bc0ce04f, 0x3f81c40de04f, 0x5c010007103701b00d0050, 0x1a2051, 0x1d60e003001680ac054, 0x1aa055, 0xd7a6b1c1ac056, 0x3f81e40ee057, 0x1ae057, 0x1b2059, 0x1af507003680c005a, 0x3f81f40f605b, 0x1be05f, 0x758380126060, 0xd916b1c1c0060, 0x6b241c0060, 0x1bd70758380182061, 0x36a5b2307303900cc064, 0x3e81e40ea065, 0x3f81c40de067, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0xdbf6c8c1e0070, 0xdbf6d441e0070, 0x1e2071, 0x1b7d07c03c80f0072, 0x1d6073, 0x1ea075, 0xd9183e01d6078, 0x7f01fa0f4075833417807c, 0xfe03f41f40f4076037017807c, 0x6eac1f807c, 0x55a07c, 0x8083f41ea07d, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x548264112087, 0x6401820a904f8244118087, 0x4f824411e087, 0x67827c11e087, 0xf906803241600a904f8264122087, 0x3ac19e0c90580280122087, 0x4f826412e087, 0x1d60d806783341920b8050027c132087, 0x6601b00b805a8280132087, 0x7381d60d0067832413e087, 0x5b82a414e087, 0x67832418e087, 0x6401600a00488238118088, 0x7883ac1920b0054824411c088, 0x3200d0058024411c088, 0x3300c105a826412c088, 0x3300d805c026412c088, 0xfc83601700a004c825012208a, 0xcbb652412408a, 0x1d608b, 0x33412208d, 0x1ba08d, 0x7381dc0de067832818c08e, 0x1a9cca403ac19e0c906082a0132091, 0x3300f906482d4132091, 0x6082c4152091, 0x688334192091, 0x78834419a091, 0x4420f407202f01700b505902b0150094, 0x2d4132095, 0x12706781bc0be050027c134096, 0x13306d817c0b805b82c814c096, 0x304142099, 0x6082e4152099, 0x7c8364192099, 0x36c13e09b, 0x6082fc16e09f, 0x7f837c19e09f, 0x4b20a8, 0x7883a41920a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x80830417e0b1, 0x8083c41820b1, 0x9c42020b1, 0x4ca0b4, 0x30417a0b5, 0x3ec0fe07b83981ac0b6, 0x4ce0b6, 0x7c83dc1ae0b7, 0x7e01f20f607a03a01b00b8, 0x1d60bb, 0x15509c01820bd, 0x8083fc1820bf, 0x1bd708003ac1c00c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x7a01f00f007483981c80c8, 0x68833c19a0c9, 0x78834419a0c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x3f41ba0cd, 0x3e80fc07c03d41c80d4, 0x8002020fe07e03e01e00e0, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x6d436460eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x448191, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x4521a9, 0x43a1b7, 0x4581c1, 0x4521c9, 0x43a1cf, 0x44a1e9, 0x4521e9, 0x4521f1, 0x4421f5, 0x43a1f7, 0x4581f9, 0x4421fd, 0x458201, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x5582aa0e0030417c0bc05802a4140040, 0x1bd70758380182098, 0x8a41f20cd06482e01600a9050026410e028, 0x6b234da1c807403601100870388144090011, 0xdeb83e41d60e00640304152091, 0xeb07003241600a004c82440c004c, 0xeb06783341900a0048822010e04c, 0x37ae0f90758380182020, 0x37560fc04001fc0e805b, 0x5e01f80eb07002000fe07903a01800a8049, 0x3220f407583041700b504c822010e034, 0x1ac80bf03f81e20eb05802a412208704001fc0fa07603a81b409a041, 0xdeb8ab01fa0f807583801900c105482440ce04d, 0xdd5e9b84c812808083e01e20eb06082a01220790340080010005, 0x37ae0eb0700320182020, 0x15505f019a08003e81e40e204d, 0x37afb2307583300fa079038813c09a005, 0xdeb81e40e2068032813406a005, 0x364617007582000fe071034014009a030, 0x37ae2ac13809601fc0eb070033018207903b01c409e03b, 0x37ae0eb0700304152020]
def ts : List Step := [⟨0xdeb89941d60e006081fc0fa020,56,0x12a025007d013b016203440928118017a019004c8097006401d003a806d00d0044806f00fd026402d006380b301aa004008300ed021a0154004800b000004ac09600c8013a013803300ac02740278098012e020801200a38103025e04c404f80a001ca03480720134⟩, ⟨0x1bd7d91eb201d60c906082a013209004381e40e2005,11,0x2000c002402160320095812c0090040c0978131⟩, ⟨0xdeb89941d60e006081fc098020,47,0x26402100340018038c03180cf0270052405300f901de02bc0a4004e00cc04300838132000002d0063812b0258027406400b301da00d406a8134028201540240147020604bc09880ac027402780980087013e02800970104⟩, ⟨0xdebec8f59026408083ac1920c1054026412008703f81e4040005,31,0x2802c001b00700140014007a00fa04a8057810a01de029800281490048043008700c8020e04240810132025604b005980550090040c0978131⟩, ⟨0x6f5c1d60e006081fc098020,42,0x26010a0160024409500a601c60388031808d027003300a5814a020e042408100000168031c095812c013a032007680d5026802b009d009e026005040240147020604bc0988087013e02800970104⟩, ⟨0x37ae0eb0700304098020,51,0x1d4006806d00cc014409500e300c604e00a480a6015e042807800f30164053004380fc0224041c08481020264000005a00c7025604b004e80c8016603b406a81340282036c02a8048028e040c0978131013e02b009d009e014004c00970104⟩, ⟨0x6f5c4ca0fe0758380182020,77,0x76028c04b4056805602500128025811800bc02f403e808901320148046804f0148028c06600ab014205240090144014c03bc05780b001ca01380a400e400cc044408900de01be03a807e80fe020e042008080b4018e02cc06a814101b6004008300ed000004ac09600c8013a04d008680550090051c081812f0262027c056013a029a02c8099009e014004c00970104⟩, ⟨0xdebec8f4dc26408083e01d60c105402440fe07d0278134040005,25,0x590040018802c003900f401f409500060214050007780a6028604300838109020404c802a8048020602b0003808c⟩, ⟨0x37ae0fe0758380182020,41,0x8900fc029803e80ef025402bc058014f011a03300a5814e0164041c08481020264000005a00c7025604b0081812f0262027c04e80c801da04d0056013a013c0280098012e020805040a3814d⟩, ⟨0x1bd70758380182020,39,0x23406601430292050805300af01e003cc0a8014d028e0504056013a0226041c084810202640278098012e0208000005a00c7025604b0081812f0262027c04e80a0019002cc0768134⟩, ⟨0xdeb83e41d60e0064030415204c,54,0x6c80e70266022008f8049023600a403180eb0188018001b80e400fa02ec0168025004e009801f0024010404dc04000fc0212040805980d502a202d409a00b4018e04ac0960103025e04c404f809d01900298077009e014004c00970104020e042807880ed⟩, ⟨0x37ae26507c83ac1c00c10548240098028,97,0x9a01b0025806980e8011e023804e00e900f601b802b804600b401cc05f805d00e4039c0708063011004d402480fc0222045006f00df01d40424081010a014602840358066022602bc07880b3007a03f8084010101fa02c807901320238045c08e8127023604d806e80840240046805e80e4016a029807700ed013c04c008380bb00fa009801b80250048023405e003e02a2035806b8152010e035409a00b4018e04ac0960103025e04c404e80c8025c041004f80a0⟩, ⟨0x1bd713283e41d60e006082a412004c,40,0xc000a402a0153026c00900840101016602d405300ee01da0278098012e0208041c04200dd0240046805e80e401ae054806a80d6026802d0063812b0258040c0978131013e027405000c8⟩, ⟨0xeb07003241820a904c82440c004c,3,0x4e006700d5⟩, ⟨0x6f5c1f20eb070030415204c,17,0x2702a800900aa815201900424081012b0258040c0978131013e028009a0151⟩, ⟨0x1a140b803ac10007103701b009a011,7,0x158015802a00c200b806f00df⟩, ⟨0x6f5c4ca0f907583801820a9,80,0x880134073008a00c203a40448126018c023408b80d701ba02e80668137019c00640ab80980146025005080d200d401b0072006601fa03f800f81080202044406a80010000035805a8134016800c0018812b0258040c04e80c80116026c0558078025a01d803b807902ac044c059803b02a2029c0770107020a02bc07880b201e403b4099009e026004b8082012f0262027c05000ea⟩, ⟨0x37ae0f907583801820a9,46,0x4980b9026e004401e003a0032038c03e808c004e04a80ac00af0214029c0ab00f101dc007c0838109020403b409a01510264041404f0130025c041005a003000620004000012b0258040c0978131013e032004e80a0⟩, ⟨0xd91e9b8332178075830417009f04b022010e08003f81f40f2071034014006a011,12,0x8601c0038802900c6019c02f80de01be03a8081806d⟩, ⟨0x6b235361c00cf05c022010107f83041780b8050027c12c079038819c0a004000f0044018008,10,0x1b00da0046023400d005b00c601f007600b3⟩, ⟨0x6f5c1d60e006683201820a9038819c022008,73,0x470052018c037005e015a056805180fb0164056c07a002d015003f407f010b0222044805980ed01aa008809900d6004a0198075807d004c04a008c011c022e0474091811a023e04a408d80c401c8009c0848102017600fc0a880b5026802d00180031025604b0081812f013a032004180800262027c0548159020202a8083009e014004c00970104⟩, ⟨0xdeb83ac1c00cd0640304152090,70,0x33806d00e002bc059007c01de03c007100a702b802840348083003c020006f00fd01fc041c0840112016603b406a8132020a035805481010154041803300eb00fa009808b811f02360310072002700320004000001f0212040805d803f02b20278098012e0208054405a8134016800c0018812b0258040c0978131013e027405000c8⟩, ⟨0x1ac80e703ac19209f04381c40a2011,6,0x4680be005e024c0970104⟩, ⟨0x7381d60cf066832413e087,2,0x7a80be⟩, ⟨0x1b23d3706642f010107583041700a004f825811008703e81e40e2050027810006a011,17,0x7c01d8018c059005c02b402cc09900eb00fa0424081011f023602940840101⟩, ⟨0x3647ac80cc85e02020eb06683241820b805a82a414009f04b022010e079038810006a011,37,0xbf01a801c0038807200ce01bc05580b2015a03cc057816002bc029406f00df01d4042008080b3026404bc09880eb00fa0424081012802300478046815f0242045c0970104⟩, ⟨0x6f5c1d60e00668304152090,54,0x7000e201ec0370053816102ba049008d00c401c801980138026003203fc080001f020e0424081011201da035408280010000035805a80a9020202a808300bb007e056404f0130025c04100a880b4006000c4095812c020604bc098809f013a02800640134⟩, ⟨0x37ae0eb070030415204c,51,0x3c022809901e8031006281220232029c08a80d0011a03040428139010003240aa80b7019c058804380fd01fc041c06a81050000035805a80bb007e056404f0130025c04100a880b4006000c4095812c020604bc098809f013a02800640134⟩, ⟨0xdebec8f59021d07583301900b5049024010007902680d402800c,31,0x1d403f80410080028400e800200d200b00418014003c020007e80fe02080420080810f0224006400080000190007c018812b0258040c0978131⟩, ⟨0x1bd7d91eb203320eb06603241820b804f825811008704001f40f207102680d4022005,22,0x6580da01700300059008d02b4050c08000f7025c04100890132025e04c40528108020205780908117⟩, ⟨0xdebec8f59029012706642020eb06603241820b8050027c12c08804381e40e204d02000d4022005,28,0x1ce03e006c804900f800a40318145016403cc05780b002ca0578052810802020444059813201d601f408481020242045c08f811b⟩, ⟨0x37ae0eb0700304152090,76,0x92015407c006701ce01b403800d9015e0428059007c01de03c007100a702cc059008f811b022e031007580e400cc00dc03e8027004a00980b1001901bc007c0838109020403f008900b301da0354011003302640414000800001ac02d405481010154041805d803f02b20278098012e0208054405a0030006204ac0960103025e04c404f809d0140032009a0163⟩, ⟨0xdebeeac4ca0f807583201820a904f82641220870388134092005,30,0x5700af00dc005402380c9019403d005b0123023a0458094011a02300310072800e01c8019807e80fe01fe040808800d6016a02ec06700a8⟩, ⟨0x6f5c1d60e00640304152071,40,0x27e028405780b0002e00540460168010203f407f01080202044009a003d0264000005a0030006204ac0960103025e0274064003f02b20278098012e02a2058c0b380800262027c0500104⟩, ⟨0x37ae0eb07003201820a9,75,0x8409f009300fa0290061812a0118028409e806500cc028803680ab02780058057810a016403bc07800a702d2004c04000de01be03a807e80fe020e042008481020220044808a00b301da008801e8132020a000006b00b5026802a408080aa020c058c06700b702ce02d00180031025604b0081812f0262027c04e80c8007e056404f00a0026004b80820151⟩, ⟨0x37afb23d3709942020eb06082a413e099048821c0f20710278134042005,45,0xab00ce02c805700af00e003b0065008b00f802d8049003a023e0458094009000b6046c08d011801420310072814401c8019806f00fd01fc03fc0810111022402cc06a813201ac02d405d80ce011202940840101⟩, ⟨0x1bd707583801820a9,59,0x1f401d012a00b602c00508143002e02300b58089014e023406100ba02d402dc067016702c600fc0548159016a03f407f00aa020e042008081090204044008880b301da035409a003d02a20418082809e026004b80820000016800c0018812b0258040c0978131013e027405000c8⟩, ⟨0xdebec8c52027012704041d60c1054012406a02900a0044018005,30,0x2f8029005a02c805380f301de0428058008800e40070050800300a6004c07e80fe020e0420080810902040430099010501b60010002800b⟩, ⟨0x6f5f647ac80e604041d60c90620304150099048021c098005,31,0x180054802900a8052405380f60126021804380ff01ee02a80838108020204b808200b3020c041402400190002007c018812b0258040c0978131⟩, ⟨0x6f5f647ac80e704041d60c906082a013e099048021c0e2005,21,0x60015200a402a014902bc02a808401010166041802400190002007c018812b0258040c0978131⟩]
def os : List (Nat × Nat) := [(328,0xdeb89941d60e006081fc0fa020), (329,0x1bd7d91eb201d60c906082a013209004381e40e2005), (330,0xdeb89941d60e006081fc098020), (331,0xdebec8f59026408083ac1920c1054026412008703f81e4040005), (332,0x6f5c1d60e006081fc098020), (333,0x37ae0eb0700304098020), (334,0x6f5c4ca0fe0758380182020), (335,0xdebec8f4dc26408083e01d60c105402440fe07d0278134040005), (336,0x37ae0fe0758380182020), (337,0x1bd70758380182020), (338,0xdeb83e41d60e0064030415204c), (339,0x37ae26507c83ac1c00c10548240098028), (340,0x1bd713283e41d60e006082a412004c), (341,0xeb07003241820a904c82440c004c), (342,0x6f5c1f20eb070030415204c), (343,0x1a140b803ac10007103701b009a011), (344,0x6f5c4ca0f907583801820a9), (345,0x37ae0f907583801820a9), (346,0xd91e9b8332178075830417009f04b022010e08003f81f40f2071034014006a011), (347,0x6b235361c00cf05c022010107f83041780b8050027c12c079038819c0a004000f0044018008), (348,0x6f5c1d60e006683201820a9038819c022008), (349,0xdeb83ac1c00cd0640304152090), (350,0x1ac80e703ac19209f04381c40a2011), (351,0x7381d60cf066832413e087), (352,0x1b23d3706642f010107583041700a004f825811008703e81e40e2050027810006a011), (353,0x3647ac80cc85e02020eb06683241820b805a82a414009f04b022010e079038810006a011), (354,0x6f5c1d60e00668304152090), (355,0x37ae0eb070030415204c), (356,0xdebec8f59021d07583301900b5049024010007902680d402800c), (357,0x1bd7d91eb203320eb06603241820b804f825811008704001f40f207102680d4022005), (358,0xdebec8f59029012706642020eb06603241820b8050027c12c08804381e40e204d02000d4022005), (359,0x37ae0eb0700304152090), (360,0xdebeeac4ca0f807583201820a904f82641220870388134092005), (361,0x6f5c1d60e00640304152071), (362,0x37ae0eb07003201820a9), (363,0x37afb23d3709942020eb06082a413e099048821c0f20710278134042005), (364,0x1bd707583801820a9), (365,0xdebec8c52027012704041d60c1054012406a02900a0044018005), (366,0x6f5f647ac80e604041d60c90620304150099048021c098005), (367,0x6f5f647ac80e704041d60c906082a013e099048021c0e2005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 328 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2c51604af25702b39588a4e50a25712888b641e1da8e6c7183811b28d886bc35b1aa8d4c6a23501a58d2468433918f0b145642a413f095041420310086f02be1550a8052829214609f84e425811f08d845021a10a08184041a40c304f82140f805101c80d4052027 else (if page<2 then 0x4ac23a91ce8d1449a1e90d086742ca13504e8224019fbcfce7e53e69f28f787b83da1ec8f5c7a73c59e14ef47553a21cc8e3a71b38d1c64e2c7103851b24d8a6af3569a84cfc67c339199ccc265f32e9958ca2646322990cc8063f31618a8c366052f69760b6a5b1 else 0x6c23601ae4d6d6afb531a84d3b69a34a9a3ecf0670b319958c9b64cb2098fec4f62330e585cc2a610b07d79ebc75e1aee1744b8e5b82dbd69cb215742b695b0ab855baaa1548a8354129554a2a4f525292147ca3150ca815404a004fe27c53c29954c926452ec970)) else (if page<4 then 0x91748824311ff8ff46ee3251898c0c57e2bb15c892448e245121890447e23310787dc3b619b0c585e42e61570a584a421e10b07a839416e07503980d3ed5f56f8c7b6bd65ea8f237903c2ddf0ec97613ae1d56ea572eb941c80e1a701b7fdb7adbb6d43699b3ad94 else (if page<5 then 0xa76537a9bb4d5a6a532a98d4c3a6152ee9754b5a43d1c28cf466a32d18e8bf457a2ad0f6851419a08501a8033fd9f5cfaa7953bb9d54e526ff36a9b44d9e6cd3659b24d6e6b534599f4cc263b2e496b4b0e553296937c96a4ad24991dc8e246f23691a48c646122f else 0xa93546ea35516a8954429e74f2))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5241 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5241 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5241 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5241 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 51, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5241 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 307) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg307 : ∀ k : Fin 1, 5241 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 5282 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (307+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 308) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5241) := by
  have h := origin1Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg308 : ∀ k : Fin 7, 5282 ≤ seedRef (308+k.val) ∧ seedRef (308+k.val) < 5325 ∧ seedMask (308+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (308+k.val)-5282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 308 ≤ i) (hi : i < 315) : 5282 ≤ seedRef (i) ∧ seedRef (i) < 5325 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5282) := by
  have h := origin2Pg308 ⟨i-308,by omega⟩
  rw [show 308+(i-308)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5282 ≤ i) (hi : i < 5325) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5282+(i-5282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-5282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg315 : ∀ k : Fin 7, 5325 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 5370 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (315+k.val)-5325) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 322) : 5325 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5325) := by
  have h := origin3Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5325 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-5325) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5325+(i-5325)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-5325) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg322 : ∀ k : Fin 6, 5370 ≤ seedRef (322+k.val) ∧ seedRef (322+k.val) < 5415 ∧ seedMask (322+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (322+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 322 ≤ i) (hi : i < 328) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg322 ⟨i-322,by omega⟩
  rw [show 322+(i-322)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-5370) := by
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5415, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs308 : i < 308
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
  · by_cases hs315 : i < 315
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs322 : i < 322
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
theorem osLen : os.length = 40 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 40, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<40) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<40) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5]
  by_cases h : i<5415
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5415 < 40 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5415) hj
    change Sat f (wantedMask (i-5415))
    rw [q]
    exact outGood f good _ hj
