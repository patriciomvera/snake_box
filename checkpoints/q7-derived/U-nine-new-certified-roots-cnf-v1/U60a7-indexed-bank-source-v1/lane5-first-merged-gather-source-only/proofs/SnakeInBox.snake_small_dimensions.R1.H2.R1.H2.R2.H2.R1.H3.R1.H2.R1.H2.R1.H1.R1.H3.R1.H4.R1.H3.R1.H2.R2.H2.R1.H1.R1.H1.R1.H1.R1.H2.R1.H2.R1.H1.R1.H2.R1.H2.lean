import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6a6800c004, 0xdeb813c09a0300100038010005, 0x6f5c0ca04d0120050010005, 0x1b0a0a403e41c20d90278124010005, 0xb401a005, 0x13401a005, 0x11404a005, 0x150019404a005, 0x372625c01d80b4052005, 0xa802500a803400e0052005, 0x33760a803280ec070005, 0x1a1507c82e4076005, 0x26812408a005, 0x32812408a005, 0x290068026812408c005, 0x29006702c0134092005, 0x5200d006502c0140092005, 0x42204e017007801e006, 0xfe024806401e007, 0xbc01e007, 0x1b80bc04e007, 0x3380bc04e007, 0x11c04e007, 0x67a73760ae01d80c0052007, 0x27812408e007, 0x6f5c0a00300100038018008, 0x9401a00700300148098048008, 0x4a015006801c00a4048008, 0x1a9acdd85200d00580268124076008, 0x34839bb0a401e40d40610278124076008, 0x5200b00500248118088008, 0x5200d00500248118088008, 0x5200c20570278124088008, 0x5200d00570280124088008, 0x5200d00580280124088008, 0x290110048014009, 0xc30248048014009, 0x42009, 0x6a68130009, 0x198e0a401940ae04d02480a402400a, 0x331c14803c81940a004d024811802400a, 0x361400b, 0x9601b007803001680a804800c, 0xa603300d8050026812808800c, 0x4200d, 0x13405a00d, 0x67a415c03e01800a804c00e, 0x36ca0ae01d80bc04c00e, 0x4b815c06e01f00bc05400e, 0xc305701b807600e, 0x4200f, 0x13c05e00f, 0xa200f, 0x11e00f, 0x3614013, 0x6601c20b804c82200b2015, 0xcc7030c130018, 0x6a68130018, 0x492018, 0x2080e406a019, 0x2080e406e019, 0x3c8164092019, 0x7601f, 0x50018004101f00f0070020, 0x1a4106001e4076020, 0x408104072021, 0x184082021, 0x608204082021, 0x4c0218082021, 0xa2021, 0x6182600c2021, 0x186023, 0xd0a84d016807903280ec070024, 0x5480a404e025, 0x3280b4052025, 0x1a40ca025, 0x14a025, 0x19e905701b8076026, 0x1b80bc052027, 0x3380bc052027, 0x19c08e027, 0x1bc0ce027, 0x14e027, 0x2000e806082d415a0a90500220080028, 0x6a01d00b80548298110028, 0x6a01d00b805a82a414c028, 0x66ec150028, 0x4b2028, 0xf905c82a4076029, 0x5200ca0580278124088029, 0x26412e052018007902c8124088029, 0x2900790308124088029, 0x1b93d20830c0d2029, 0x7482a4112029, 0x7482e4152029, 0x7602b, 0xd603b01780b005682a811802c, 0x11083b01780b005702b414802c, 0x67a415802c, 0x4ba02c, 0xa603300ca05c028013408802d, 0x36819409a02d, 0x97015a02d, 0x67a415c02e, 0xa804c8258124033819802e, 0x6202f, 0x82031, 0x30c168034, 0x1a9ad09e6ec16c036, 0x685416c036, 0x9904b81400600104076038, 0x9640d2039, 0x172039, 0x7a03b, 0x7e03b, 0x64021809003b, 0x2a012c04001e20c306082e009803b, 0x19bb079033809c03b, 0x19e9057019c09e03b, 0x19e905701b809e03b, 0x1fe0c305781c00c203b, 0x6e4f42a0b905b82a40ca03b, 0x1b650f804001e40ee07403400e003b, 0xdb283c00e003b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x1b93cf4028810c03b, 0x66e810c03b, 0xcc6827813803b, 0xcc6838414203b, 0x7c832418603b, 0x6e4818603b, 0x1b93d2084041e203b, 0xcc683f81f803b, 0xdc983f81f803b, 0x36ce03b, 0x6f5b72603b, 0xd4d030010c040, 0x7002000c105e02dc140040, 0x7002000c105f02f0140040, 0x6904180040, 0x960182041, 0x974182041, 0x328134092045, 0x1bc0ce047, 0x14409a049, 0x3c81640aa049, 0x3081640ae049, 0x398148068030c13a08c03401840ae049, 0x3c81840b2049, 0x348207903901a80d2049, 0x6781bc09e04b, 0x8003c41dc0cd06182b40e004c, 0x2000ff07883b019e0cd06182c00e004c, 0x358c1cc078830c15a04c, 0xcdd83c819804c, 0x1840a204d, 0x7c02000f1074033416004d, 0x4001c20d8061827c0c004e, 0x2000ff07883a019e0cc06302380e004e, 0x8003c41d00cf06182bc0e004e, 0xe703b81a00cf065031811c04e, 0xe703fc1a00cf065031811c04e, 0x7381a00cf06182fc13e04e, 0x39c0e1067830c13e04e, 0x6b1839c0ff078837818604e, 0x7381dc0de067832818c04e, 0xd85663419c04e, 0x15004001e20ee06181c00a204f, 0x97019e04f, 0x5201c20d906182640d0050, 0x1e20e1064030c15a0a004401c00c0051, 0x6c281a8054, 0x6c281ac056, 0x510218100058, 0x1b2059, 0x1ba05d, 0x6d981d40e607203800d4060, 0x60010207e03e01e00e0060, 0x10007883a01c20c906182640e0060, 0x1fe0f907883a01c20d805c02800e0060, 0x45a10007083701b00d005d0248114060, 0x8003841aa0d00618274132060, 0x3c41c20d50618274132060, 0x4500fd07c83a01c20d806802e0140060, 0x1a4103901a80cc064, 0x36cda4105d01a80cc064, 0x1b40d2065, 0x1d2069, 0x18606b, 0x1da06d, 0x1de06f, 0x4001e20ec064830c152070, 0x4001e20ee064830c152070, 0x38210007883a01c20c305802bc15a070, 0xf804001e20ec074038415a070, 0x4600f207883b81d40e807082e8160070, 0x12c07c02000f10740334160070, 0x7c02000ff07883a019e070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01d0070, 0x542070, 0x186087, 0x248070835c1860b8050027c132088, 0x7201d00d00648318188088, 0x11e089, 0x2a4132089, 0x1a2089, 0x18608b, 0xd603b01780b005682a814808c, 0xd603b01820b505682a815208c, 0x11e08d, 0x2b413a08d, 0x33415a08d, 0x37c13e08f, 0x14208f, 0x186093, 0x492098, 0x6a01d00b505682a414c099, 0x7581fe0e106b831816e099, 0x6082f415a09d, 0x7e82f415a09d, 0x37c0fe05f82d815c09e, 0x39c0ff078833c18609f, 0x7002000c105f02f01700a0, 0x30c1820a1, 0x1a20a1, 0x1860a3, 0x7482e41520a5, 0x9641720a5, 0x5b82bc1520a7, 0x4b20a8, 0x9601620a9, 0x7883a41920a9, 0x7c83c41d20a9, 0x6a815c0ab, 0x4ba0ac, 0x3c41620ad, 0x7e82f416a0ad, 0x7e830417a0ad, 0x7301fa0f107083341860ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x7f83c41de0af, 0x1c108003f01f20f607403901700b4, 0x4ca0b4, 0x1860bb, 0x3fc1be0bf, 0x18a0c3, 0x18e0c3, 0x54025c0e403c41920c3, 0x1960c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x3c41a20c9, 0x3c41a20cf, 0x7f837c1ae0cf, 0x7f83841be0cf, 0x3c41c20d1, 0x7f83e41ee0d7, 0xa803e010007883b81d00e1, 0x1fe0fd, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x420181, 0x45a199, 0x4521a9, 0x4621a9, 0x43a1ab, 0x4421ab, 0x4421ad, 0x4621ad, 0x43a1bf, 0x4501c1, 0x4621c1, 0x45a1c9, 0x4381cd, 0x4421cd, 0x4601cd, 0x43a1cf, 0x43a1d7, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4601f9, 0xa804b8258, 0x353598f, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3615ac7, 0x7002000fd06182e015a040, 0xfc04001fe0f907403601ae0b8, 0x18603a, 0x186071, 0x3800c305c02b4140040, 0x74030c01e007, 0x74030c15a04c, 0x30c132039, 0x30c0f2039, 0x30c0b2039, 0x30c0d0039, 0x6180e405e020]
def ts : List Step := [⟨0x618184072030,48,0x54012c05e80bb001e00000090019017e01f0038805f021e044c0450130025e00e401301310264041009e002d00c6024c09c80ee025801bc06580be027a01cc042007d027601e0033813e008c04e804000e50198021409a8136⟩, ⟨0x30c0c2039,45,0xf700d0014c08380d10192031c094011e01c604cc047006a027e03d0043807800ce04f80230102010c01ec082807001b604e805f00ea00ac0170098012f010003940428081026a0330077012c00de04f40658136⟩, ⟨0x30c072031,36,0x188019c09b806900d4021803d810500e002f8075005600b804c0097808001ca021404080cc01dc04b0037813d019604d804180b30280022405f810001fe03f80810135⟩, ⟨0x30c15e039,77,0x87017402d808b800300aa00000740011027001ac0360019027c00ec01e0041026e03100970103007c044c045008600e000e4013013a026204c808200ea00ac0170098012f010002040168063012604e4077012c00de032c05f013d00e6021003e80850106040808500b3011202fc08000ff01fc01ec08281150168050009d80b002780330072807e00fe04d409b0141⟩, ⟨0x186039,47,0x31808f80c1026e00c00220032027c019c0a100830166050007700ea02580158037805c017c04f409d007001fc03fc0800101020402fc07c007200be02240408110011404c0097808001ca033004280cb00f604d809a8105⟩, ⟨0x3820e8070830c15c0ad,27,0x32003a808800ee03d006080c5018c040008080f801020218098012f01000394066008501de01ec09b0135020a047c094011e⟩, ⟨0x3e00e806182b815a06e,27,0x3d00648087020e028403a803500ee00c407d81010204020404f8139010c04c0097808001ca033004280ef00f604d809a8105⟩, ⟨0x3820e806182e015c0ad,62,0x2b005500b203d8058810b026802bc010007d00a4024400e802f017600900198076011001cc05480f4020c041c065007a018205140598144025604a008b811f023c03f807f81000202040805f80360052041003e00890102044c045008600f604d80828130025e019c04000e50198021409a8139⟩, ⟨0xf803b81d00c305c02b815a04f,49,0x1700ae00000478001007e00900210073026e02cc08300e4021801e807f00ff0200040405f8036005204c4099010400e201c8044808102240228065808600f604d80828130025e050c0348139028c00cc033808001ca03300428135⟩, ⟨0xe003441860b805702b409e04d,41,0x1700ae00000478001007e00900210073016604dc083010a01c803f807f8100017e00d8014813102640410038807201120204089008a00f604d8082814300d200cc033808001ca03300428135⟩, ⟨0x1860ae0278134082020,27,0x80170046015c047803f008e00d8014813102640410038807201020448045014300d200cc033808001ca03300428135⟩, ⟨0x3300c306082e015c065026810404e021,32,0x4000001b80d00092005c05800e900ae010c047813102640410045008100d2019c04000e5010a009402200cc016601080448135017e040007f80fe⟩, ⟨0x7581fe0e106182640ca04d02480bc052027,20,0x1ba02bc0360027009c03ec0970103006c00a409681310264041004080cc022602280428135⟩, ⟨0x3ac1a807f83a01860b8057013c09a041,34,0x68005400ac052c03980b501660110021014901fc03fc08000890102021803d8136017601d803e00bf026004bc029002f00660414033808001ca03300428135⟩, ⟨0x1c006182e015a040,10,0x718137011c04c0097808001ca03300428135⟩, ⟨0x1d607f83b81d00c305c02b815a04f,7,0x460095014c028e04e40a68146⟩, ⟨0x7001fe0e806182e015a04e,46,0x6f00e2007e010805980d9010403e408480a401c2029c09201260190041c03a80fe01f603f407f81000202040805f8132020801c4039008901020448045008600f604d80828130025e020007280cc010a04d40a1814d⟩, ⟨0x3fc1dc0e806182e015c0ad,6,0x928126029c051c0a78146⟩, ⟨0x2980cf06601bc0ca050027813408800c,5,0x650056018c04c80ab⟩, ⟨0x22d068033018609903281800a004d02200c005a00c,33,0xac009602dc01500b200ca019006900da01f001c402f810f02260450045008600f604d80828130025e020007280cc010a02cc0448135017e040007f80fe⟩, ⟨0x3b81d00c305c02b815a04f,61,0xdc01d203dc096006e00c60548048807301e402d4059805202940110021002c005e02ec0a48148006601d805500fe01fe040005f807c0112044804500cb028601a40338139029a05180910127022c04a408c012a019403d004381500204021803d8136020a04c0097808001ca03300428135⟩, ⟨0x1d00c305c02b815a06f,56,0x540130032802d0176034c030005101be00bc04100d5006a036005180a8020e01d40a980ed0248046c08d0126024e032807a008702a0030407d80fd0202040805f807c00e2017c040810f01140218098012f00d2019c04000e501980214077807b026c04d40828139⟩, ⟨0xe806182e015c0ad,48,0x1040358052806001c4019807680f401e202400718124023604680438107007e0498093814f00ea00c80a28077006205500a68146020204080388072010204480450086026004bc04000e5019802140a180ef00f604d809a8105⟩, ⟨0x2210e403f41860b905702b409a02c,44,0x1ee016800600f101e001f4000001c00c2016000b805c004601cc07380e900ae03f00960063008e00d80148131026404100408113011404c009780cb00d2019c04000e50198021407780f400f604d809a8105⟩, ⟨0x39c0fd06182f415a04e,28,0x1660108053003f0116020807880df01fc03fc0800102017e04c4099010400e201c80448112011402140a18075010204d40660101⟩, ⟨0x3f41d00d0061830015c0ad,55,0x2440a900bb00e603c802880b5016600c0017804400840114019003f011603f807f8100017e04c4099010400f801c4039005f01120440089008a028601a40338122005a05580900129024e032407a008600f604d80828130025e020007280cc010a04d40aa8139⟩, ⟨0x1fa0e806182b815a04e,38,0x7000a50118023404800e302b0055c0330156023e048008e8124025404a40930127019203d00868086026004bc04000e5010a04e40aa810700ea0204066010100f604d809a8105⟩, ⟨0xe806182b815a04e,75,0x2c000007d002c026000f0091012c025401200bb00e6014404f00ce006000bc05780b301aa033c01a80820210042405200e1014e048009201220252049809380c801100564083807501fc03e807d80fd01fe04000808102017e00d801481310264041003e007200be0224040811002260228043007b026c0414098012f00ce020007280cc010a04d409c8155⟩, ⟨0x6182b8150065,16,0x5c0050056026204c80820081028601a4033808001ca03300428135⟩, ⟨0x74030c15c0ad,41,0x2a00ca018c00380050258000002b8014009c01b403c815b005e02ec019807602b4055409c80bf020a04c4099010400f801c402f810f011404c009780cb026c01a4033808001ca03300428135⟩, ⟨0x30c15c0ac,20,0x2000b80570258018807701310264041004080cb026c01a4033808001ca03300428135⟩, ⟨0x6182b80ca029,58,0x4100b9019a02b801c003a015e025001e8021002002b404180b300b6003407f00ff0200040805f812d0112044c0118047005200d802f005d00fa03b003980eb0012000000b806900ce02000728081026204c808200be021c02280428143019605700ae807b026c041409a80cc⟩, ⟨0x30c15c029,48,0x3e00d00490006005c013400d004f0178057803980eb0012000000b8023008e02fc07c0036005204c4099010400e4017c0448081021c044c0450130025e032c03d8136020a050c0348067010003940660085026a02f80ae015d⟩, ⟨0x6182b80ce047,8,0x9a0248028008001ca03300428135⟩, ⟨0x6182b80ce005,55,0x1d0073004001a600c80ab80ed0062021c08e01190248030404d81230242026807980d701380274007016000ea01d8080810202640410089808a01960218098012f0100039407780be00ae01f4076008500e603ac02b015f010205700ae807b026c041409a80cc⟩, ⟨0x30c15c005,61,0x3f011600c806a00ed0062047008c80c10246048404d00d70138027403280c00054012000380bb02c2001008080bf026204c8082007c00e201c802f810f022204480450086026004bc0a1806900ce020007280630258015c065807d01d801580af8081019805700ae807b026c04140428135⟩, ⟨0x30c15c04c,29,0x9a013a0404040808600f604d80828130025e05740608030002600000b1013102640410033808001ca033003901100114021402f8135⟩, ⟨0x1860ae,40,0x50024c0b180bb002a0058017801300000588039807d01d603b002b015f02b8057403380bf006c00a409681310264041003e008102260228098012f01000394066008500f604d809a8105⟩, ⟨0x1860790328134092007,44,0x10402e0050010a015c00e00598018012800f404b80b10050008804c00910126009007f00ff0200040805f8036005204b40988132020801f004481130114021803d8136020a04c0097808001ca03300428135⟩, ⟨0x64830c15a0a9,18,0x4380f401ea03080618102010c01ec09b0105026004bc04000e50198021409a8164⟩, ⟨0x30c150065,25,0x4a0036018c02e0023025801580748047006c00a40820081021c0228098012f010003940660085026a032c09b0143⟩, ⟨0x3a018604e,16,0x14401d40808081010c01ec09b0105026004bc04000e50198021409a8164⟩]
def os : List (Nat × Nat) := [(319,0x618184072030), (320,0x30c0c2039), (321,0x30c072031), (322,0x30c15e039), (323,0x186039), (324,0x3820e8070830c15c0ad), (325,0x3e00e806182b815a06e), (326,0x3820e806182e015c0ad), (327,0xf803b81d00c305c02b815a04f), (328,0xe003441860b805702b409e04d), (329,0x1860ae0278134082020), (330,0x3300c306082e015c065026810404e021), (331,0x7581fe0e106182640ca04d02480bc052027), (332,0x3ac1a807f83a01860b8057013c09a041), (333,0x1c006182e015a040), (334,0x1d607f83b81d00c305c02b815a04f), (335,0x7001fe0e806182e015a04e), (336,0x3fc1dc0e806182e015c0ad), (337,0x2980cf06601bc0ca050027813408800c), (338,0x22d068033018609903281800a004d02200c005a00c), (339,0x3b81d00c305c02b815a04f), (340,0x1d00c305c02b815a06f), (341,0xe806182e015c0ad), (342,0x2210e403f41860b905702b409a02c), (343,0x39c0fd06182f415a04e), (344,0x3f41d00d0061830015c0ad), (345,0x1fa0e806182b815a04e), (346,0xe806182b815a04e), (347,0x6182b8150065), (348,0x74030c15c0ad), (349,0x30c15c0ac), (350,0x6182b80ca029), (351,0x30c15c029), (352,0x6182b80ce047), (353,0x6182b80ce005), (354,0x30c15c005), (355,0x30c15c04c), (356,0x1860ae), (357,0x1860790328134092007), (358,0x64830c15a0a9), (359,0x30c150065), (360,0x3a018604e)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 319 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x3c71d5cd4065f32997b0bc05dd27411fc8da46922a110c84e41e20b10487e23e71e68ec87283801be8db469c3441a08c546263121870c346163091710b604f0254126092448c24511488903c01b90db86c834c1a40cf06342cc15809e04e41280910358130092011 else 0x6d0b681b3cd9c6cd3665b16d7d6ba35cdae4d706b6b581abeced67332498dec6d612ae756beb5d5adac2d5b0ac95492a35500a74520a8c5450a214ed27653ae9cc4aca54d2a492e47b234519c8cc45622ad146892447a1d50e48604201fe4fe07e23f09f7cfae7a4) else (if page<3 then 0x985cbca54b27893a47de3b91db8e946ea3711b58d8c6463071658a944de1e50d585dc27212b092848c22a10d07c83dc16e0b505181d407e020ff67dbbed1f0ef6d7ab3d55ea6f5079f3c89dd6ed576a3a01ccce5b716b769bb2dd16e8372db80dbe6d8b6b5b4eda6 else (if page<4 then 0xc9564a724191fc8d64671fb8dcc3fe1e70cf854c27e133095843c1fe0fb06b82ec135ffeff17debe45eeef1f75abaa5cf2e5f718b84dc22dad6c0b4fd82abd95eaadf56c2b515a3ad05652b03572ab55566a7d4ff9e2cee675f3a49be4dda6e53669b0cd82645319 else 0x7c63e2ff14f89fc4be1df02f7afbd3d81d43e5370cf863c2ee1670af84dc10e01efc77e1befdf6efb377bbabdd56e9b74bb9ddc66e2b703b5fdaded576a9b53da8ed0365bac9d5e6aa7513a7cd3ae9a34859f4cee66eb3639b0cd6e5fb263930c9764b725992b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 51, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 307) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg307 : ∀ k : Fin 1, 7327 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 7367 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (307+k.val)-7327) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 308) : 7327 ≤ seedRef (i) ∧ seedRef (i) < 7367 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-7327) := by
  have h := origin3Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7327 ≤ i) (hi : i < 7367) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-7327) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 7327+(i-7327)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-7327) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg308 : ∀ k : Fin 1, 7457 ≤ seedRef (308+k.val) ∧ seedRef (308+k.val) < 7498 ∧ seedMask (308+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (308+k.val)-7457) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 308 ≤ i) (hi : i < 309) : 7457 ≤ seedRef (i) ∧ seedRef (i) < 7498 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7457) := by
  have h := origin6Pg308 ⟨i-308,by omega⟩
  rw [show 308+(i-308)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7457 ≤ i) (hi : i < 7498) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7457) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 7457+(i-7457)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7457) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg309 : ∀ k : Fin 1, 7837 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 7876 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (309+k.val)-7837) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 310) : 7837 ≤ seedRef (i) ∧ seedRef (i) < 7876 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (i)-7837) := by
  have h := origin15Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7837 ≤ i) (hi : i < 7876) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (i-7837) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  simpa only [show 7837+(i-7837)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt15 (i-7837) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg310 : ∀ k : Fin 9, 7919 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 7961 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17) (seedRef (310+k.val)-7919) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 319) : 7919 ≤ seedRef (i) ∧ seedRef (i) < 7961 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17) (seedRef (i)-7919) := by
  have h := origin17Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7919 ≤ i) (hi : i < 7961) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State17) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17) (i-7919) := by
  simpa only [show 7919+(i-7919)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt17 (i-7919) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7961, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State17) j)) : ∀ w ∈ ws, Sat f (val w) := by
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
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs309 : i < 309
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs310 : i < 310
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin17Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 42 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh18) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 42, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh18]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18]
  by_cases h : i<7961
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7961 < 42 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7961) hj
    change Sat f (wantedMask (i-7961))
    rw [q]
    exact outGood f good _ hj
