import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xcbb0248114004, 0xe005, 0xdeb819409203500a0030010005, 0x36460eb05400d406002900c8030010005, 0x6c8c4e024e07582a00f20300148030010005, 0x6f5c0880350148030010005, 0x44009e0300100044010005, 0x4600b00380100064010005, 0xd6407382200eb06803241200870180080010005, 0x6c8c2500f007582a007003001780a4010005, 0x1b2307581a00b00500278124010005, 0x148044012005, 0x148064012005, 0x2480a4012005, 0x114012005, 0x6f5f647a6e07582a00fa07102d814009e0490100050018005, 0x4401a005, 0x9401a005, 0x11401a005, 0x13401a005, 0x4400e20500148080022005, 0x364611007582a00f207102800a4022005, 0x6402a005, 0xd402a005, 0x5300fa071028013402a005, 0x12805401a007003001680a4032005, 0x37ae0fc05402000fa07a03881a00b805101a80a4032005, 0x34dc2ac09403ac1620910340100032005, 0x34dc12807803ac19e0cc064830415009104381a0032005, 0x1a80a404a005, 0x9402a00d003801800a404c005, 0x37ae0cd0268124052005, 0xd9183ac0e20580278124052005, 0x1b23cf303ac15009803880d4060005, 0x1af40e603ac19a08c026012408a005, 0x32813408a005, 0x53019807d0388134092005, 0x37ae07d03c8154092005, 0xdebeb201d60c906082a013209004381c40a2005, 0x23008a03c812405202000c8028010006, 0x4400e20200088038018008, 0x1bd7d3703ac19a08003e81c409a02000a0044018008, 0x4400a00300100044018008, 0x6f5f37019e050026813008002080f0070030010005001e008, 0x4600f202000c8058028008, 0x8c01e40b00290100064028008, 0x9402a00d00380148098048008, 0x9402a00d003801800a4048008, 0x12805401a00ce03701a80a4048008, 0x6f5c150068033814009204401c00a4048008, 0x5200e20670278124088008, 0x5200d0058028012408c008, 0x9942f014804001e40d006702c0140092008, 0x35380eb0640248120009, 0x1d600b, 0x4400a0030010004401c00c, 0xdeb81f40b603c010007c02800c, 0x6f5c0fa05b01d808002800c, 0xa603300d805c028013408800c, 0x3600d, 0x4200d, 0x5380dc05e028013c08c00e, 0x27807c02200f, 0x93c02e00f, 0x4f80fc03e00f, 0xc405e00f, 0x93c0be00f, 0x11e00f, 0xcbb0240114010, 0x1bd707583801820710248080032011, 0x2080c4052011, 0x3880c4052011, 0x3880c405a011, 0x388104062011, 0x388144092011, 0x38814409a011, 0x38814409e011, 0x12e017, 0x359027007583701b00d0048821c098018, 0x66e0130018, 0x8403e019, 0x104042019, 0x1c80d4052019, 0x2080e4052019, 0x3c80e4052019, 0x3ac1c006002d0164092019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x132019, 0x6f5c0f403e01e00ec06401a, 0x19b806c0304152099048823010e01e, 0xcf02f814009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x1c006082f01700b005001fc07e01f, 0x3f817c09e01f, 0x6f5c1d60e0066030413007d038813c052020, 0xa0020008203e01e00e0060020, 0x19b80880278120087038813c060020, 0x1bd707583801a00cd05002601220880300130052021, 0x7a021, 0xba021, 0x19b804c0240114021, 0x142021, 0x3380dc052027, 0x1b2307582000f206802c00e006a027, 0x19c08e027, 0x1dc0ce027, 0x14e027, 0xaa852024e08083e41920c105c02c015209f0438130080028, 0x1f20d006482e01600a9050026410e028, 0xab044a0eb06c02e01600a9050026410e028, 0x4520e806c03241880b805802a410e028, 0x6798150028, 0x4b2028, 0x3880c405a029, 0x3880c405e029, 0x388104062029, 0x36462ac14809c04b00eb06683241320910438130072029, 0xd9183ac0fa071028013c082029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x1a1405702b005c02c, 0x34dc0eb03f810407e02c, 0x5c0100071036019c0a0030, 0x5c010007103701b00d0030, 0x3881bc0da031, 0x162031, 0x5a81d406a033, 0x4ca034, 0x1f407a035, 0x3e81d40aa035, 0xbe03f010007d03881940b8035, 0x3e81e40ea035, 0x1a6e0db03d81d60be05c029812c036, 0x4ce036, 0x3f81e40ee037, 0x5e010007903b01d00d0038, 0x19e612702a0130039, 0xd37690417403a, 0x7a03b, 0x3f81f40f603b, 0xbe03f010007d03d01c409a03c, 0xbe02000fa07a03a01b00b803c, 0x1f408203d, 0xbf03f810007f03d01b80bc03e, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0xe0030417c0bc05c02c0140040, 0x4e2040, 0x808304162041, 0x80830417e041, 0x5200d0058028012408c044, 0x18a045, 0x5380dc05e028013c094046, 0x33813c092047, 0x33815c092047, 0x3539a6d0e403a01b00d0067822010e048, 0xd4e69b4190048, 0x38814409a049, 0x3c81640ae049, 0x1b2307581c40d2049, 0x1b2307581e40d2049, 0x192049, 0x2d813c09a04b, 0x1d60e006683241600a004c82440c004c, 0x1d60d006783341900a0048822010e04c, 0xeb06e034019a0a0048823811004c, 0xe603b01b80cd065031011804c, 0xe603b01b80d0066832811804c, 0xfd075834019a0b0050024812204c, 0x35900eb06803341900c1054824812204c, 0x7301d60dc066832412204c, 0x6b203981c4075836c12204c, 0x3980eb068033413604c, 0x3980eb068033414204c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0xb801fc0fa07103701a00a004d, 0x1f40ba04d, 0x3e81c40da04d, 0x99019a04d, 0xab419a04d, 0xd646a6c19c04e, 0x3f817c0b604f, 0x3881bc0ce04f, 0x3f81bc0ce04f, 0x3f81c40de04f, 0x5c010007103701b00d0050, 0x1e00eb0700338190051, 0x1a2051, 0x1d60e003001680ac054, 0x1f40ba055, 0x17c0b2057, 0x3f81dc0ce057, 0x3f81e40ee057, 0x3c81dc0ea059, 0x1b2059, 0x1af507003680c005a, 0x1f40ba05b, 0x3f81f40f605b, 0x6eac1f808003e81e80e805c, 0x1ba05d, 0xbf03f810007f03d01d80dc05e, 0x1bd707583801a20c90540260120060, 0x758380126060, 0x358e0e006d03581a8060, 0xd916b1c1c0060, 0x6b241c0060, 0x1bd70758380182061, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x3e81e40ea065, 0x3f81c40de067, 0xdbf6c8c1e0070, 0x1e2071, 0x1ee077, 0xd9183e01d6078, 0x6eac1f807c, 0x55a07c, 0x8083f41ba07d, 0xab01fa07d, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x1560aa84400d805c02c01520a004c8244110087, 0xcc03601700a004f8264110087, 0x1560aa852027012c06601b00cc0500264110087, 0x4c8244112087, 0x648244112087, 0x548264112087, 0x1c106c02e01600a004c8244114087, 0x19907403601a00c904c8244118087, 0x1d60d806783341920b8050026411c087, 0x29c11e087, 0x33702700cc03e41b00b80500264122087, 0x13806601f20c90608264122087, 0x3ac19e0c90580280122087, 0x6a701f00f007583601a00cf06482a0122087, 0x4f826412e087, 0x6b826412e087, 0x6601b00b805a8280132087, 0x3300d805b82a4132087, 0xc803041520a00488238118088, 0x64019a0c90580280122088, 0xcbb652412408a, 0x1d608b, 0x33412208d, 0x13608d, 0x7341a00cd0580280124091, 0x1a9cca403ac19e0c906082a0132091, 0x304142091, 0x6082c4152091, 0x688334192091, 0x68833c19a091, 0x304142099, 0x7c8364192099, 0x1ba09b, 0x49e09e, 0x4b20a8, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x8083041720b1, 0x80830417e0b1, 0x8083c41820b1, 0x9c42020b1, 0x4ca0b4, 0x4ce0b6, 0x8083e41820b9, 0x1d60bb, 0x15509c01820bd, 0x1ba0bd, 0x1bd708003ac1c00c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x6883341920c5, 0x1d60cb, 0x3741aa0cd, 0x3741b60cd, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x8083e41ee0e9, 0x1da0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0xab0520266132096049c0fe, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x438191, 0x448191, 0x45a191, 0x438199, 0x440199, 0x450199, 0x43a19f, 0x46219f, 0x43a1b7, 0x4581c1, 0x4421c5, 0x4521c9, 0x4381cd, 0x4421cd, 0x4401cf, 0x4601cf, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x6f5c5540cd04001f40e204d0248050010005, 0x19b80cf02f814009a04b024410e01e, 0x37ae0f9075838019a0c906082a412207d014008002800c, 0x1bd715603f81f00eb07003040e204f0268080032008, 0x1b230be04041d60c103e81e40e204d01e00e006a005, 0x37ae0eb0700304152098]
def ts : List Step := [⟨0xdeb83e41d60e00608260120020,57,0x2b00a6024404b00af0160052409f81450104051c0a300b20042002002580c1013e00a00238014008a037409580d9023004540968128025404940a880d2029e053409380e301f0038808a0016001801c80ab804f00200110000014a029604980a7015001a603e406800d4⟩, ⟨0xd91e8502500eb05401c40d00380148064022005,8,0xf6002400c804701b40420084800c⟩, ⟨0x37afb23d3704041d60c105401f40f205b0100064022005,35,0x1f000c8062008c024404b01490104021806600cb01c204ac08b811601b205640a6008c007203280978130022204a0095012502a2038800b001000a801e80390126⟩, ⟨0x37af9b80e606781d60d0066826010004c02080f0070030010005001e008,3,0xac05780b0⟩, ⟨0x6f5c1d60e00608260120020,67,0x2c80ad808d012c04fc0a2808c0008051c0a3014c007e002002581590050011c00a80d9022c03740ad00cf0184027c02b80580058009c03d002d00a803700ac0010008804b4097012f022200d8094015101a4053c0a681270002038c07c00e202280058006007202ae013c000014a029604980a7015001a603e406800d4⟩, ⟨0x1bd707c83ac1c00c104c012406a020,57,0x3101aa004800d00850072032802a813602400484071001600f204a4092001d000e0148006004f025c0238046014c00f601d4084810800e80084000014a029603e4068007202ae049806c8115025005380a800d30222037408c00e1023204500a880d201a8053c0a68127⟩, ⟨0x1bd707c83ac1c00cd0608260080020,81,0x5a010200ec04a00cc000a0254066809a028202a8058813a01f803dc08000e8013e0574047808e0118053003d807500e80084041810e01040524089001b012c04bc09b010802120444091811c0254049407180f801c4003002780000294052c07c80d001fc044007081190256037408c015100f2036408a8114025004a4092007202ae04980a7015001a6034806a014f029a049c07d015c⟩, ⟨0x1bd7d3703ac15008003f81f40e20680208080032005,10,0x3e001900c4014c03b0091025e04c00390126⟩, ⟨0x6f5c1f20eb0700304130020,46,0x78009f0174009003080b202bc006c0af807901ba04ac07080d90230046408a812f026404a0094812402a203480a7814d024e000007180f80294034007c80e20228013c0a5807202ae04980a7015001a6035007f015c⟩, ⟨0x6f5f6460fc07582a010007d03c81c40b803801a80a4010005,15,0x1b006a808a005c0214043001d025e04d409b0120024204a4092007a⟩, ⟨0x37afb23cdc04041f80eb06683241820a804b024812207d03c81c40b60380148080028008,33,0x3802a604f800880af027000bc07e00f700ec024404c010d012c052405c008202c204ac097812a024a000007100fe00f403a007180f8029403e40650100⟩, ⟨0x1bd7d91eb202020f8075836019a0c906082a012c09204881f40e205b01c0080028008,42,0x4381400112036c0a200ed0216042806700ad015002ac05d80be019602e407080e001be04680b100ba01e2040009b814d024e0544071007201fc037007400e301f005280a58126029c054007c80da⟩, ⟨0xdeb83ac1c00c104c01f40e2020,45,0xba003801840b1812f01c603e008a015c00a801e8064009f004e000401b004d0058030802b8058005a04b800b000c00e4055c000014a01f2034006e016001a4053c0a68127009e052c093014e02a0034c06a00da⟩, ⟨0x69b855812808083ac1820b104881a0032005,2,0xd8097⟩, ⟨0x6f5c1d60e006082600e2020,44,0x15604000590155017403c00b2811a01ba03780b2012f02a2038c07c011401fc057003d009f004e03700b000d2029e0534000812e001800000a500f901a000d80390157009e052c093014e02a0034c06a0127⟩, ⟨0x37ae0eb0700304130020,61,0xbd019c035406380d7019802ec06580ca0174038406e80f0022e045808600d902cc030804f805700b0009c01680dc02c003f80ae012e026e04800908036025004a4092015101a4053c0a681270002038c07c00e202280058006007202ae013c000014a029604980a7015001a603e406800d4⟩, ⟨0xdebec8f4dc29013809382020f9075830415005c01e00c4048008,39,0x23c04700b3011802200a6003000f6035403a807400f2021406e812b01c2036408c0119022a04bc09b0108021204440900121025004a4092015101c404180390126010405200950125⟩, ⟨0x1bd707583801920980300130052021,18,0x80006401640534093806801d0038c07c014a01a0019c07c814b024c05380a800d3⟩, ⟨0xdebec8c2020eb06081e40e206702d813c09a04601e00e006a005,12,0x176026c07080bc023403740ab00b4026604d80a880a5⟩, ⟨0x1bd70758380182098,73,0x11601ba0364043016a011401ac03600d5004605a405d00f00184027c02b805800ac01a8017007a01b805a00400005003a000c04101480116017804b005000a2019c0330065007801a00b3800c00e4055c027811f025e04d40900121025004a4092012a024a0544069014f029a049c00000e301f005280a58126029c054006980d001a803e40710114⟩, ⟨0xdeb83f810007f03d01b80d006702b8140092008,7,0x3100670033018a02740988137⟩, ⟨0xdeb83e41d60e00640304120020,63,0x33004200c3018405b006c00d5011c00e40010017011802080a6014900f602580240049008200a801400a2009400d404f812d021004240888120024204a4092012a024a038806c81150250038408c812b01ba046008a015101a4053c0a6812700200110000014a029604980a7015001a603e406800d4⟩, ⟨0x1ac814804402020f907583241820a904c821c0e204c0100044010005,25,0x6e00ba01780238049010000f800300ba01d802c80950125029a049c0a58126029c054008101100206010c0140010⟩, ⟨0x1bd7d640a402020f907583241820a904c821c0fa0710100044010005,32,0xe204f404d00e6012c00e80398049010000a400a002a003002dc05b004b02dc04b4099012a024a05380a800e202040440095811801d200400838103⟩, ⟨0x8a41f20cd06482e01600a9050026410e028,5,0x11b00e201bc0838103⟩, ⟨0x6b234da1c807403601100870388144090011,6,0x5d009e009803040a68150⟩, ⟨0x1ac80cc84402020f907583241820a904c824010e07102600a004000c,41,0x11b015202bc08200fb00b803c801f0063017403b0021803702e2042c0400170028604f80a2813d027604f0091811c0204044007480440294052c093014e02a003e40520107020602c80a68127⟩, ⟨0xab05202580cc03f81b00b80548280132087,8,0x2580414087010f01ca03d007a80e9⟩, ⟨0xdeb83e41d60e006082a4120020,60,0x1aa01f40428080010405c005c003a016e02d80258172027a05cc039800e001605bc081816d0020011008f812d026404d009b0120024204a4092000001c603e00a5014b024c05380a800d301a003e4071010202d6044008c80d9022a04a009580dd023004500a880d201a8053c0a68127⟩, ⟨0x37ae0f907583801900c10548244098008,73,0x9200be032c08980c90152008804d0032015c035403001450284035802d80e401d402fc06400be001402e808080c1015803e80590131026804dc09001210246047009481240254049400000e20204044007081190256037408c015101d205ac07180f80294052c093014e01a003e407f80a2013e054006980d9022a045006900d4029e05340938128⟩, ⟨0x1bd707c83ac1c00c806082a4122008,31,0x600a900a0004805d4099012a024a00000a5014b024c053807c80d001c4036408a812801ba046008a015101a4053c0a6809f02a0034c06a0127⟩, ⟨0x6f5f647ac815603ac1900c105c02a413209204882000fe07d0388130088028,42,0x2180f6007a04e4030007000b6032004c809c01aa035805f80be0174040406080ac01f402c809881330268048009081290248053408100e901c603e00a5014b024c053807c80ff0144027c0a80127⟩, ⟨0xdeb83e41d60e00640304152091,49,0x8501aa020806c00b8016a028001200b602ee003800681760144027c0990134026c04800908129024800000a5014b024c05380a800d301f20340071016b0220036408a812801c2046409580dd023004500a880d201a8053c0a68127⟩, ⟨0xeb07003241600a004c82440c004c,5,0xa60164053409380d3⟩, ⟨0x6f5c1f20eb0700304152020,58,0x38809a027a00e80b9815400e601e400c00bf016802dc05b001302f202f805d00f00206041c0bc00ff02e8047c09901340252049000000e301f005280a58126029c054006980d001f20388081016b0220036408a812801c2046409580dd023004500a880d201a8053c0a68127⟩, ⟨0x6f5c1f20eb0700304120020,28,0x4c00500b68044025a000007180f80294052c06800f902d6036408a811401a4053c0a68127025001c80bd0126029c054006980d4⟩, ⟨0xeb06783341900a0048822010e04c,2,0x538101⟩, ⟨0xdeb83e41d60e00640304098020,71,0x32400780ae0044004800b8145028400c8041013c01aa052407700d6012c032005f8078004002f806000ba02f803e8059013102680480090812a024a0388081011001c2046409580dd0230054403c81290248036408a8114025003480a7814d01ce05ec0b580e301f0003404f812700e405e8000014a029604980a7015001a603e406800d4⟩, ⟨0x6f5c1f20eb0700320182020,28,0x3e00900be809f026400000a5014b01f2034006c81150250037408c011402a203480a7814d024e01c80bd0126029c054006980d4⟩, ⟨0x1bd707c83ac1c00c906082a012204c,70,0x4380f300d201b4091014001aa034400f00eb0276035808f011d00ee03bc03f004e02160434040010001f405e4059011f025e04d009001210000038c07100590204044009580dd0230041803c80720252049008180be017403f40b580f80294052c093014e01a003e40a800d301b2045409400e1023204500a880d201a8053c0a68127⟩, ⟨0x37ae0f90758380182020,38,0x5a80b402fe02f805d00fd02fc05ec03c807202f4037407080d90230046408a8134025004a4092015101a4053c0a6812701f005280a58126029c054006980d001a803e408a016b⟩, ⟨0xdeb89941d60e006081f40a004901d8080018008,34,0x5080340184035401c8002002e0208098813502400484094812401c404500518025000005280a58126029c054006980f901a003700c000d201a8053c0a68127⟩, ⟨0x6f5c4e00eb07003040fa0710280124076031010003c018008,50,0x4800ca01ae030806a80c601b001fc0498092011c0384020011a00840178082812b029005240c08025026c04dc090012102520490095012502a200000a5014b024c05380a800d301f20340071011401b8060006900d4029e0534093808d⟩]
def os : List (Nat × Nat) := [(344,0xdeb83e41d60e00608260120020), (345,0xd91e8502500eb05401c40d00380148064022005), (346,0x37afb23d3704041d60c105401f40f205b0100064022005), (347,0x37af9b80e606781d60d0066826010004c02080f0070030010005001e008), (348,0x6f5c1d60e00608260120020), (349,0x1bd707c83ac1c00c104c012406a020), (350,0x1bd707c83ac1c00cd0608260080020), (351,0x1bd7d3703ac15008003f81f40e20680208080032005), (352,0x6f5c1f20eb0700304130020), (353,0x6f5f6460fc07582a010007d03c81c40b803801a80a4010005), (354,0x37afb23cdc04041f80eb06683241820a804b024812207d03c81c40b60380148080028008), (355,0x1bd7d91eb202020f8075836019a0c906082a012c09204881f40e205b01c0080028008), (356,0xdeb83ac1c00c104c01f40e2020), (357,0x69b855812808083ac1820b104881a0032005), (358,0x6f5c1d60e006082600e2020), (359,0x37ae0eb0700304130020), (360,0xdebec8f4dc29013809382020f9075830415005c01e00c4048008), (361,0x1bd707583801920980300130052021), (362,0xdebec8c2020eb06081e40e206702d813c09a04601e00e006a005), (363,0x1bd70758380182098), (364,0xdeb83f810007f03d01b80d006702b8140092008), (365,0xdeb83e41d60e00640304120020), (366,0x1ac814804402020f907583241820a904c821c0e204c0100044010005), (367,0x1bd7d640a402020f907583241820a904c821c0fa0710100044010005), (368,0x8a41f20cd06482e01600a9050026410e028), (369,0x6b234da1c807403601100870388144090011), (370,0x1ac80cc84402020f907583241820a904c824010e07102600a004000c), (371,0xab05202580cc03f81b00b80548280132087), (372,0xdeb83e41d60e006082a4120020), (373,0x37ae0f907583801900c10548244098008), (374,0x1bd707c83ac1c00c806082a4122008), (375,0x6f5f647ac815603ac1900c105c02a413209204882000fe07d0388130088028), (376,0xdeb83e41d60e00640304152091), (377,0xeb07003241600a004c82440c004c), (378,0x6f5c1f20eb0700304152020), (379,0x6f5c1f20eb0700304120020), (380,0xeb06783341900a0048822010e04c), (381,0xdeb83e41d60e00640304098020), (382,0x6f5c1f20eb0700320182020), (383,0x1bd707c83ac1c00c906082a012204c), (384,0x37ae0f90758380182020), (385,0xdeb89941d60e006081f40a004901d8080018008), (386,0x6f5c4e00eb07003040fa0710280124076031010003c018008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 344 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1800bdc5e42c51620ac853029214109f84a8216109083440a20310087f83ca1db0e907143801bb0ae05542941490a184f825411b08d04282060e607203841be0d406903401860b904f827813809b049821c10c08203e01c80d406503201740a205002280f8052027 else (if page<2 then 0x39f9c7ce2c6af35099f8cf866a3309938c8a64332018fcc3a61630917d4bc45e12ef1760b9a58b2c015e4ace55e28b9428a044e226d12b895849f24991908b6455229914089a43f21f10f086e42e21590787fc3651b10d786b03531a88d4067c33918f0c7461e30b else 0x52aa9454a0a4f52528f946ca3150ca85540aa0250027f13e29eb4f4a79d3c89e14f0276d3ac9cf4e026e53389954c926453049764b825b52969484a1250523e91d48ba39d1a28a844aa2510f486e434216509e84d421209d0087ef3f11ef0f687b23d39e14e98744)) else (if page<4 then 0x75c3ac9d4ae9c7213901c34e036d6b671aecd726b0b57da9ed4c6a53511a78d30694b495a3ed1d68db445a1cd0a678338598ccae653b26d932c4f625b0a983ebc35dc2ed5744b8e5b82dbd6d8b4e5a2ac3d618af45742b8d5b4ad856a2add56aaac54faa0d504a81 else (if page<5 then 0x9b7cdaa6cf3659b24d726b53589a2ccfa66131d975cb925ad2c394b49f24df25c92d495a49323b91b48d246323091748b64412188ffc64231f1818974492247122890c48223f11987e43ee1db0d885e4296129087842c2060e505b81d4069f42f967b6bd51d8eec2 else 0xa50d27e92d48ba44520e8e1467a3351968c745fa2bd15687b42c9e7cf2e78b3c49ddceb6755394))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5241 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 18, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5241 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 338) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg338 : ∀ k : Fin 6, 5241 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 5282 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (338+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 344) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5241) := by
  have h := origin1Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) := by
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5282, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs338 : i < 338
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State2]
  by_cases h : i<5282
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5282 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5282) hj
    change Sat f (wantedMask (i-5282))
    rw [q]
    exact outGood f good _ hj
