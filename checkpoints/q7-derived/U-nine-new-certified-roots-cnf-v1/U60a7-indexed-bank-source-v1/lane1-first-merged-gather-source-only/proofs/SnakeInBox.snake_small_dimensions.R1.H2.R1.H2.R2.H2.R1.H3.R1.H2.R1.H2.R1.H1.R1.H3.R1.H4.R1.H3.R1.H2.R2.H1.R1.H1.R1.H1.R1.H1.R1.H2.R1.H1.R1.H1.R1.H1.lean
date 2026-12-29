import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe806402a005, 0x1680a404a005, 0x3280a404a005, 0x3280b404a005, 0x26812408a005, 0x2a812408a005, 0x32812408a005, 0x2a813408a005, 0x9302980cc036017009c044006, 0x1780a404e007, 0x9402a00d00300148098048008, 0x9402a00d003801800a404c008, 0xa403200d00580280124088008, 0xa403200d0058028012408c008, 0x9502a80d403a01700ac04400a, 0xae811400a, 0x9602b007803001680a804800c, 0x9602b00d803001680a804800c, 0x9602b00d803c01800b404800c, 0x9702b80dc03001780a804c00e, 0x1780ac04e00f, 0x3780bc04e00f, 0xaa03500e805c02c0154088014, 0x4c80e4032015, 0x4c80e4032017, 0x492018, 0x1c80dc052019, 0x3c80e4052019, 0x4c8164072019, 0x2c815c092019, 0x308164092019, 0x3081640ae019, 0x4c825c12a019, 0x3e80f405a01d, 0x30817409a01d, 0x3081740aa01d, 0xb3813c01e, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb48144022, 0x1c80a404e025, 0x1e80b4056025, 0xd3039815c0a8053828810c026, 0xd3039816c0ae054029c144026, 0x3380bc052027, 0x3881a4092029, 0x3881a40ca029, 0x3881a40ce029, 0x3c81c40d2029, 0x3881b409a02d, 0x3881b40ca02d, 0x3e81c40da02d, 0x3881bc0ce02f, 0x3f81c40de02f, 0xb802000e206e03601a00a0030, 0xda02f01700b50590290128034, 0xdb02f81700b7059029812c036, 0xba817403a, 0xbc8184042, 0xa703380dc05e028013c094046, 0x33815c092047, 0xe403a01a00c90630310110048, 0xe403a01b00d00648310110048, 0x3881a40ce049, 0xe603b01a00cd065031011804c, 0xe603b01b80d0066831011804c, 0x9f019a04d, 0xe703b81a00cf065031811c04e, 0xe703b81bc0d0067831811c04e, 0xbf819c04e, 0x3f81c40de04f, 0x9f819e04f, 0x7881c40d2051, 0x7881c40de051, 0xc101a8054, 0x3c81d40ca055, 0x3e81e40ea055, 0xeb03d81bc0d806b831812c056, 0x3f81840be057, 0xc281b405a, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xf004001c20de06e03601a0060, 0x4081fc0e2061, 0xa401c2061, 0xc501c8064, 0xc581cc066, 0x7881c40da069, 0xc681d406a, 0x7882040e206d, 0x542070, 0x4081fc0f2071, 0x7883a4162071, 0x7883b4162071, 0x7883bc162071, 0x8083c4162071, 0xc881e4072, 0xfc04001f20f40740360170078, 0x4f826412e087, 0x5b826412e087, 0x67832418e087, 0x6b833c18e087, 0x73833c18e087, 0x492098, 0x7c82e416a099, 0x6c8354192099, 0x708364192099, 0x7c8364192099, 0x6c835c1aa099, 0x7083641aa099, 0x7c83841b2099, 0x6f835c19e09f, 0x70837c19e09f, 0x7f837c19e09f, 0x7b82fc16e0a7, 0x4b20a8, 0x4ba0ac, 0x7c83d41ca0b5, 0x7e83d41ca0b5, 0x7e83e41ea0b5, 0x7c83dc1ae0b7, 0x7283341920c5, 0x72835419a0c5, 0x73833c1920c7, 0x7e83841ba0cd, 0x7f83841be0cf, 0x410127, 0x37ae129, 0x40c12b, 0x42812b, 0x37ae12d, 0x40412f, 0x37ae12f, 0x37ae149, 0x42414b, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae161, 0x37ae171, 0x4381a5, 0x4441a7, 0x4381b5, 0x4441b7, 0x4501b7, 0x4381c9, 0x4441c9, 0x4381cd, 0x43c1cd, 0x4481cd, 0x44c1cd, 0x4541cd, 0x4341cf, 0x4481cf, 0x44c1cf, 0x4441d7, 0x4381e1, 0x4481e1, 0x4381f9, 0x4401f9, 0x4441f9, 0x40a203, 0x412207, 0x42a213, 0x43a21b, 0x44221f, 0x44a223, 0x452227, 0x45a22b, 0x9704b0248, 0x522258, 0x54227d, 0x54227f, 0x6d43672317, 0x34a9a3f, 0x35b9ac7, 0x3615af5, 0x3671b23, 0x36cdb51, 0x37adbc1, 0xe005, 0x46005, 0x86005, 0x86007, 0x11404a005, 0xa4032009, 0x7401a005, 0xb403a00d, 0xbc01e007, 0xa200f, 0xa200d, 0x162031, 0x3e01d, 0x3a00b, 0x7601d, 0xb601d, 0x13a01d, 0x17407a01d, 0x8403a019, 0x1c40a204f, 0x1c40a204d, 0x1c40a2049, 0x1c40c2051, 0xce065, 0xd6065, 0xd6067, 0x1ca065, 0x1b40ca045, 0x19c08e027, 0xda06b, 0xde06b, 0xd602b, 0xfa06b, 0xfe06b, 0x1fa07d, 0x2040fa05d, 0x2040fa03d, 0x1f40da05d, 0x1f40da03d, 0x2040fe077, 0x2040fe05f, 0x116087, 0x126087, 0x186087, 0x1860a3, 0x16208f, 0x16208d, 0x162089, 0x1620a1, 0x1a20b1, 0x13e093, 0x13e08b, 0x17609f, 0x1b609f, 0x176093, 0x17608b, 0x1b60bb, 0x3c41620af, 0x3c41620ad, 0x3c41620a9, 0x17a0bb, 0x17e0bb, 0x1760b3, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x1ba0db, 0x1be0db, 0x1b60cb, 0x1ce0e5, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1fa0eb, 0x1fa0bb, 0x1fe0db, 0x1fe0bb, 0x1e60db, 0x1e60bb, 0x1d60db, 0x1d60bb, 0x6901c80ac0540294144024, 0x14a025, 0x14e027, 0x15602b, 0x172039, 0x17a03d, 0x18a045, 0x18e047, 0x192049, 0x19604b, 0x1b2059, 0x1ba05d, 0x1be05f, 0x1f2079, 0x36fe323, 0x6f041fc07e, 0x35edacb, 0x6bdb592305, 0x6c935ee30b, 0xd09679415c02e, 0xd656a7419804c, 0x6e541f0078, 0xd0b67a415802c, 0x66eb31a2cf, 0x337598f, 0x66eb31a2cd, 0x679b3722d3, 0xcf466e45b22d3, 0x33d19bd, 0x67a33762d3, 0x685b37a2d3, 0x34259e7, 0xd0a679c15c02e, 0xd09679415802c, 0x34299e505702b005c02c, 0x34299e9, 0xd0b67a415c02e, 0xd0a679c15802c, 0x347da13, 0x3481a15, 0x3485a17, 0x3535a6f, 0x6a6b4da2f3, 0x6a734de2f3, 0x358da9b, 0x6b235362ff, 0x3591a9d, 0x6b2b53a2ff, 0xd646a6c19804c, 0x35e9ac9, 0xd7b6b241ac056, 0x3611add, 0x6c2b5ba30b, 0x6c8b5ea30b, 0x366db0b, 0x6ce3616315, 0x36a1b25, 0x6d43646315, 0xdb36cdc636317, 0x6e4b6ca323, 0x3725b67, 0x6e536ce323, 0x3781b95, 0x104023809c02e00f003c014006, 0x4340c20510248114086, 0x111031814c096047022010e006, 0x113031814c096047022010e006, 0x8901b40ba04f027012408a, 0x114037817c0a004f825811c01e, 0x8881e40ea07303901840a2, 0x8901fc0fc07903a81b40ba, 0x11204001fa0f4076037017807c, 0xd4e69bc190048, 0x1acad378bcc190048, 0x6f5c08802400a0030010005, 0xdeb821808c02600b0038010007, 0x8100a00300100038018008, 0x6f5c0a00300100038018008, 0xdeb82700b803c010007402800c, 0xdeb83980ec06e034019c08c026, 0xd20684c168034, 0xd916c2c1c0060, 0x1b24d7a8c2c1c0060, 0x6e541f807c, 0xde06e4c1f807c, 0xd20684c16c036, 0xd21685416c036, 0xd366954180040, 0xd376904180040, 0xd38690c180040, 0x1a6ed1f8bac180040, 0x1a70d208bac180040, 0x6f0772a0f3, 0x5a4043, 0xc586280c3, 0xcc60aec124004, 0xa801e20b1, 0x7201d00d8068032418c088, 0x6d9b4da31b185828c0cc042, 0x66e018609c, 0x33702cf, 0x33702cd, 0x12c04a00d00300148098048008, 0x66e013c09c, 0xcc60aec124086, 0x33180a3, 0x663018600a, 0x2fe0e703c41dc0e706f023810e04e, 0x2d8094039c14e0870340194060008, 0x66e013e086, 0x12c04a00d006501800a404c005, 0x13e05300d805c028013408800c, 0x186023, 0x1b66d858c6c0cc064, 0x33c8022, 0x3900d80680324186099, 0x679b3742d304e021804401e, 0xcc6036c10c00a, 0x4440e806c03401920c6061028812408a, 0x29406a02d0130096005, 0x19e6cdd0278138022, 0x1b66d858c6c1cc0e4, 0x372a322, 0x6e4c614073, 0xc586280eb, 0xcf366e0044004, 0x6d436462f2, 0xcc7007400c004, 0xcdd663413c09c, 0x3374023, 0xb385980db, 0x67981b6022, 0x6f5b7260db, 0x6e576720bb, 0x37adb67, 0x1acad4e853019807102e012805a00c, 0x1af518d83940cc05a, 0xdb383f81e407d, 0x6b2b53a0ec06f03701940c9062021c0e2051, 0xd84e9bc1ca0da06603200e2068016809c018005, 0x35ea2ea, 0x6d441fc0ea, 0x372a30a, 0x6c2f5ee0fe, 0x8003f41d00e507083601aa0d00648280110060, 0x1820b1, 0x33cc2d9, 0x6bd41b40a3, 0x66eb31a0bb, 0x347f9ba060028c084040, 0x33700bb, 0x6d446460f2, 0xd208bcc180040, 0x1bc0d85eb7464430a, 0x6bd74de2f2, 0x6f046442ea, 0x5e42d2, 0x3374043, 0x1a14cf3896016202c, 0xb60162028, 0xd20e6e8180040, 0xd7a8c6c628071034816808a029, 0x1bc1dbf6ce7595a6f18b0c506082f307e83e41700b705882a012c08703c016808a02f0148090010005, 0x1fa0f907b03b01d00e506683101700b105201e00c804c, 0x19bb06002d0080034, 0xd7aeb773782d2, 0x66f331e2ea, 0x1798b645a60a3, 0x36c9b0b, 0x3729addd378c2c5e60da, 0x6e535ea30b, 0xdeb81c409e0300178080018008, 0x12c08b04501f808003f41f20ec06e03541700b505881f00f0071, 0xcc70074032009, 0x6b774de2f306d02a00e205a01c00c005202400a0030010005, 0x67985e401d, 0xdeb6b7417605a, 0x69c74dfa41, 0x685b3762d9, 0x6e540fc07c, 0x7882c406a01d, 0xdebe6381e20ac05401c407003001780b405201d]
def ts : List Step := [⟨0xdebe6385e40f106c03341920b1037013005e02d014809403a00e,42,0x4b80a80084025008900f502d0055401d810e005402e40a90014030c0000014800201c8039407380c601de017c02f00c8017a021805d8018003206f002e0167018201a400d00ab00ec03c003a80f1⟩, ⟨0x1bd7d916c2f4df98e17903c416205101780b405201d,47,0x29804d0093008805e807b80f6007602e00c3000a001606f40360158026e053c02500490198032806580bf01c6039c0300069026a020402301b2017602f402e016701900068055807601e001d407880c1026804e00d08130⟩, ⟨0x69bf4839bb07882c408001d,88,0x56042401c80210070041c048808f0120023805400a60136026802200fd01f803dc07b00e201c200ec00100b8030c02f80aa01be02ba006c08581bc008c06c805d8185027606b40d3019400a002f409281b9036e041808100f401e603c8077013402560474095012f007404e0092016002c406840d181b8033e030407180e701880314077806000b8059c03480c8003402ac03b00f000ea03c40588133026006ac0dd8198⟩, ⟨0x34df9bb07882c408001d,13,0x135026404e00d181ac0248048c095012e037e02c40998130⟩, ⟨0x1af518581f00e206a034816808a029,11,0x6a002d014001fe06780b1815a0302051409e01b1⟩, ⟨0xd7a84b01e20ac03881a408a03001680a404801d,21,0x62030405100a1817800b404140818050032a070406a80220024004c0180059005e031405900bd⟩, ⟨0x361630a03501980c805a,10,0x3101820288050c0bc005a020a040c0280195⟩, ⟨0x1bd7d7ae6381e20ac05401c406002f01680a403a00f,39,0x63c02b805a028003fc0cf016302b406040a2813c0362070c01980d3004400480088015005a002c0e101510004061800c00be0378031403481b4003402ac03b00750164020404200bd⟩, ⟨0x3649af518585801c008002e01600a0020,2,0x130159⟩, ⟨0x1b24d7a8c2c2c010007e83e41e80ec074033417009904001f00f005802800f404001d,9,0xa801440538031807e00e00714063810c⟩, ⟨0xdebee5753a30b07883101700b505881e00da05802800b403a014,56,0x2b20090038004b00c606cc05080aa0152029c04c8098012c01080890155038c01dc08d815a00ae00c801a005b0066039007380c600be018402f005c02ce01a4064001a015601d8078007501e2023005e8140027804e008e01170230046409f819e0302058c0a28135⟩, ⟨0x37afb24d7ae9bc62830407e83e41e20da05881fc0d806a034014008a03601700b4056027011007401e005,58,0xcb804b03240020021817e00e000f00ac80de00aa015c01b80d2019a012002380090110051804000a50148020c041000f0182038c07280e601ce030806180c4015a02b8030805e00b8059c03480ab00ec03c003a80f1027402c409981300114023405e8050018a02d8084810a⟩, ⟨0x1bd7d926bd74de31418203f41f20f106d02c40fe06c034014008a03601700b4056027011007401e005,2,0x6a81c8⟩, ⟨0xdebe9bf48198e17983c416205001680a404401d,67,0x7240dd015a0044004800981c70230047008c800b0038006c00e810b028004fc0e1010d036a06780b18151000400040c08145027806100d80050024206280ab8127023407100aa00bd01820314077805c02ce01a406401bb03680068055807601e001d40788179035804e009a8132024604a809700b1026604c00408084⟩, ⟨0xd37e9034262f307e83e41e20da05c02c412c08702d011405e02900a0030010005,36,0x2b8006c0d481b50174030402e0167003402ac03b00f000ea03c408a80af0166050009e0138022e046008c813f033c06040b18145036002c4099813000a004d40990114⟩, ⟨0x6f5f4dfa40d098bcc1fa0f9078836816a0b104f821c0d805a028013805e02900a0030010005,67,0x29804d00a0008a018c087007200e005580ac80dd00aa00dc0168030031e03ec02b800302a2072c03c806a0228030407180e700c2018002f008d00c801a4055807601e001d40788046026c045c08c813f006c01700b3805a01ae06e806c0183015e02cc0a0019e0302058c0a281b0016204cc098013c00a004e009a8132⟩, ⟨0x37afa6fd20684c5e60fd078836816a0b104f821c0d805a028013805e02900a0030010005,17,0x3700ba00c408e01cc006c06e806c00c100b8059c04681b000a002c40998130⟩, ⟨0x35ea31b18a096025007103781a00b403001780a401e005,5,0x5702ea063c00b0035⟩, ⟨0x6f5c10207d010007402800c,4,0x2aa036406d00c6⟩, ⟨0xdebebd463631412c02000e206c03401680a003001780a401e005,4,0x6e0738040808d⟩, ⟨0x6f5f5ea31b18a096010007103601680a003001780a401e005,5,0x18f00ae00c001781d0⟩, ⟨0x1bd7d37e9034262f3078836816209f04381b00a002f0148074010005,40,0x3a2073c02d00d602b407340ab81bb000205500d900bc00b8059c064001a015601d8078007501e203040c180af016605000cf018102c605140d800b1026604c009e0050018a04e009a8132⟩, ⟨0x6f5c0fa06d010007402800c,4,0x2aa037006d80c6⟩, ⟨0x29008003e41e80e807083701a00cf05c027c132078,8,0x150028804f806300a801c80380056⟩, ⟨0x37afb95d4ee90342631b18583f41e20e506782c413e08003f81a00ba05001780a403a008,57,0x7a027206a803e004f0236012c0138023004805640ea011c02b8042000e001b003a042c0b6800c005a01e00c780d00182039c06280ac00be018402f005c02ce01a4064001a015601d8078007501e204e0040808c02ae06ec08b8118023204fc0cf018102c6051409a8112⟩, ⟨0xdeb81b40ca02900a0030010005,3,0x5440688003⟩, ⟨0x37afa6fd2066e85e60f1058814005201d,94,0x5400a2013e018c029007200e0015808e01c500380074085800c005a075403c018f00ae07580dd015a03a6016802c805b01a607480230136022e04640c18140027e02bc0d9019e02c602cc00080bc0302051409e0184036001400bd812102fe06280ab8129025804a00e500c101cc039c06100c5018c03bc056006100bc01700b38069019006ec0da011f003402ac03b00f000ea03c40bc8188035804e009a8132024604a809700b1026604c0040808c⟩, ⟨0x69bc5e60f1058827c0b4051,53,0x6602fa051c05400a6013e0278029007200d801180a80136022e05940ac8119028004fc057819e02c602cc0c08145027806c00cd005001d603a407400e601ce018402f0069015601d8078007501e202c40998130027004d409900cb0192033002e0167⟩, ⟨0x7403681b00d006783241840ba0510278138087,6,0x54017d0294019807000df⟩, ⟨0x11204001e40ea07083681b00cf06682e8162060,8,0x29a01fc03f005200a2027c07300e7⟩, ⟨0x1a6f17983c41b40c205882880f006002d0138098048,48,0x29801f403d8168007e025005401da008c046c0a8013600e0045c0ac81190306050009f80af031806780b180b3023806040a2813c0360014007280e700c2017802e016700d202ac03b00f000ea03c40588133026004e009a8132⟩, ⟨0x1bd7d37e9033742f307882c405201d,53,0x10d02a206440a80002022e00000cb017c020203e807c80f803b6007000c01bc02e205c00d28127030e05fc0ec00cc0194032406580c003ae030406180c5018c03bc02f805c02ce01a40c401b4023e0068055807601e001d4078812e016404e009a8132⟩, ⟨0xdeb6bd75ba05a,9,0x1420316068002801b1028a02d40d780b2⟩, ⟨0x7903c41d40e106d033c19a0c906102e81620a2049022810e060,16,0x15007680be806c00cc039c030805e00b8059c03480ab00ec03c003a80f1⟩, ⟨0x6bdb59231617f07382900f106f03201620870280138092008,21,0x1e001c04e40200067021c0160022817201c6039c030005c02ce0068055807601e001d40788046⟩, ⟨0x1b95d7b69bc62c2f30aa05201e20ea07083781b40cd06102e81620a2049022810e0600280138028008,39,0x5c003004d02b4012c08e007e022401bc038011100a6014804f00a60134077c0a801de01cc039c030805c02ce01a4055807601e001d4078800002c6051408c0135008c04d808b8132⟩, ⟨0x6bdb4de31617985302900f107083781900b104381b00c00500270134018008,20,0x13c014c0530112013405d80ef800502a0039807380ad00c201700b38135000004d808b8132⟩, ⟨0x1a6f1858bcc2a814c0a403c41b40c205d02c414409f04381800a004e0168050018008,47,0x26c054004502fa01b003301e10064046c0f0007202b2038c073806000bc01700b38069015601d8078007501e203a00748183015e02cc0a0013c027004d40230136022e046409f819e0302058c0a281b0016204cc0980132⟩, ⟨0x1acad4e85301e20cc0648318162061028013805a01d,24,0x14c024c04d003e008804340880176031c008c019011b01c6039407380ad00c0017802e0167017a011809b010f⟩, ⟨0x1b9518a0c1039e15407883341920c606102c4144092045018403a014,30,0x1200170098015c025811c00f60434035806d022200f80be80930150029804d809a01ca039c02f005c02ce01a4055807601e001d4078810f⟩, ⟨0x1bc1d7b6b242c00e006f833c13e0710308140040019,8,0x4e008002a8139022c01c40398113⟩, ⟨0x1af6d378c585e61ce0a403c41bc0b1043814009c008,14,0xef815000cc011407180e700c001700b38135008c04d808b8132⟩, ⟨0x1acad378c585e6148067831c10e0710308140032008,8,0x1c010000f805802a001a0033010e⟩, ⟨0x6bdb5923160eb06982900e606f032018c0bf05702a014e0a204c82580e20580280124010005,14,0x27006e009604e4003003d001a003803a00400058016008c0109⟩, ⟨0x6f5f5eda6f18b0c505e61d60d303781900c605f82b81500a7051026412c071030814005a01900a0030010005,12,0x2a2001c002005701f607a000f8150026a04c80438117⟩, ⟨0x69bf4819ba17983c416201d,91,0x7900f181e90290079c0a5809d011e02a4054009c013607980f2805603c4011809b0118022e04640a0013f015e06780b180b30302051409e0001016c06c002801b200c800000ec00e901d0062405e817402dc05a80ce816b02d8069409381ae024406640d301dc0118022c044808703ba06b009c01350264030407180e501cc030806280c601de01700b380ac00d203200588133026006d008f801a015601d8078007501e2048c095012e⟩, ⟨0x1c807403241860b1,6,0x1f010f01ca039c07a80f6⟩, ⟨0xd646a6c3980ec065031016204c,4,0x8204dc07200e7⟩, ⟨0x1b0b07503981c80ae02800c005e0290100030010007,12,0x28035406a005a010a0600051818d02a6055005f000a⟩, ⟨0x1b66d8583a81cc0e4,9,0xaf027c016002b80cf019c01680c000b4⟩, ⟨0x1a6f07882c408001d,78,0x28186001a07b401700ca029e07b00f580950126029804d0044003a01180de01b2010e06340f7013b00a006980c481220240047809a0135017a05a80b880fe01fa03f007b80f601ea04e00d28127007606840db01a303d404a809701b4034e069008f81c0016204cc09800c101c6039c0cc00c3018a0318077805f00c0017802e016700d2032000d00ab00ec03c003a80f1⟩, ⟨0x1a6e061830008001d,18,0xb0803a025a066c0930124024200a00b5017102ee038806180c4018c04a8097015f⟩, ⟨0x1b6717503f81f80f2,6,0xa201a202b4056c0c80143⟩, ⟨0x12805401c40ce03001780a4048008,3,0x2c0168030⟩, ⟨0x4b015806b01800b404800c,3,0x4806a80d3⟩, ⟨0x33cf9ba07882c408001d,94,0x4900a900720524034017300b000bc0a0817800b407cc0f9006502b8006c0858046027a06f00d90084010204ec0db80020162069809a0133024402d8098802802cc05bc01d819c023c06900c400c101c6039402e016700d203200f8012701de02f40d2815e016004e00c980ec01e603d0083019d036806b4091812a025c057c00d00ab00ec03c003a80f1004a03a8061001001da030c02800ee018a07c40820102020000e80620161025a04980cc01ef⟩, ⟨0x1b66d368c2c5a412c09403a81580a803880c005e02d0148030010005,8,0xb405a40f981f20050000805b8164⟩]
def os : List (Nat × Nat) := [(445,0xdebe6385e40f106c03341920b1037013005e02d014809403a00e), (446,0x1bd7d916c2f4df98e17903c416205101780b405201d), (447,0x69bf4839bb07882c408001d), (448,0x34df9bb07882c408001d), (449,0x1af518581f00e206a034816808a029), (450,0xd7a84b01e20ac03881a408a03001680a404801d), (451,0x361630a03501980c805a), (452,0x1bd7d7ae6381e20ac05401c406002f01680a403a00f), (453,0x3649af518585801c008002e01600a0020), (454,0x1b24d7a8c2c2c010007e83e41e80ec074033417009904001f00f005802800f404001d), (455,0xdebee5753a30b07883101700b505881e00da05802800b403a014), (456,0x37afb24d7ae9bc62830407e83e41e20da05881fc0d806a034014008a03601700b4056027011007401e005), (457,0x1bd7d926bd74de31418203f41f20f106d02c40fe06c034014008a03601700b4056027011007401e005), (458,0xdebe9bf48198e17983c416205001680a404401d), (459,0xd37e9034262f307e83e41e20da05c02c412c08702d011405e02900a0030010005), (460,0x6f5f4dfa40d098bcc1fa0f9078836816a0b104f821c0d805a028013805e02900a0030010005), (461,0x37afa6fd20684c5e60fd078836816a0b104f821c0d805a028013805e02900a0030010005), (462,0x35ea31b18a096025007103781a00b403001780a401e005), (463,0x6f5c10207d010007402800c), (464,0xdebebd463631412c02000e206c03401680a003001780a401e005), (465,0x6f5f5ea31b18a096010007103601680a003001780a401e005), (466,0x1bd7d37e9034262f3078836816209f04381b00a002f0148074010005), (467,0x6f5c0fa06d010007402800c), (468,0x29008003e41e80e807083701a00cf05c027c132078), (469,0x37afb95d4ee90342631b18583f41e20e506782c413e08003f81a00ba05001780a403a008), (470,0xdeb81b40ca02900a0030010005), (471,0x37afa6fd2066e85e60f1058814005201d), (472,0x69bc5e60f1058827c0b4051), (473,0x7403681b00d006783241840ba0510278138087), (474,0x11204001e40ea07083681b00cf06682e8162060), (475,0x1a6f17983c41b40c205882880f006002d0138098048), (476,0x1bd7d37e9033742f307882c405201d), (477,0xdeb6bd75ba05a), (478,0x7903c41d40e106d033c19a0c906102e81620a2049022810e060), (479,0x6bdb59231617f07382900f106f03201620870280138092008), (480,0x1b95d7b69bc62c2f30aa05201e20ea07083781b40cd06102e81620a2049022810e0600280138028008), (481,0x6bdb4de31617985302900f107083781900b104381b00c00500270134018008), (482,0x1a6f1858bcc2a814c0a403c41b40c205d02c414409f04381800a004e0168050018008), (483,0x1acad4e85301e20cc0648318162061028013805a01d), (484,0x1b9518a0c1039e15407883341920c606102c4144092045018403a014), (485,0x1bc1d7b6b242c00e006f833c13e0710308140040019), (486,0x1af6d378c585e61ce0a403c41bc0b1043814009c008), (487,0x1acad378c585e6148067831c10e0710308140032008), (488,0x6bdb5923160eb06982900e606f032018c0bf05702a014e0a204c82580e20580280124010005), (489,0x6f5f5eda6f18b0c505e61d60d303781900c605f82b81500a7051026412c071030814005a01900a0030010005), (490,0x69bf4819ba17983c416201d), (491,0x1c807403241860b1), (492,0xd646a6c3980ec065031016204c), (493,0x1b0b07503981c80ae02800c005e0290100030010007), (494,0x1b66d8583a81cc0e4), (495,0x1a6f07882c408001d), (496,0x1a6e061830008001d), (497,0x1b6717503f81f80f2), (498,0x12805401c40ce03001780a4048008), (499,0x4b015806b01800b404800c), (500,0x33cf9ba07882c408001d), (501,0x1b66d368c2c5a412c09403a81580a803880c005e02d0148030010005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 445 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x234919c89e44220b8f4c7403771ae8d4469e32d1958ca45f62f917b8bd45822be15d8a8452828413489a04a624712289004021fa0fa87d03e41ea0f4078c3701820b8045c22a10006c03581aa0cb06402ac1540a605182340f206e03681b00d606903381940be057 else (if page<2 then 0x4082020fbe7d43e41e6cf287933c91db8eb47553901c7ce3c6fa37b1bd4de86f33789bb0dc864532218fcc686332f3973cb865c22e09700b7e5bd2d41674b285872c11568a925442a11504a8051c28093e49e64f127493609a64c125992a494c4a42501228910477 else 0x6c0b5ddae4d6f6b3b55da8cd426a0b4f9a76d2b6913461a1ecf56012d2d694b2958bac49622b10587ac39618b095842bb15d6aea5582ab9530a84541aa054fea7e53ea9f14f6a71537a925490a4050e285132e9694a4a4e926692b49323951be8de46aa3491a08c5)) else (if page<5 then (if page<4 then 0x7753b1dd88ec075ebaf1d74eb9756bab1d56ea97543a9dd4aea375039f5cf6e7973c39ddcece7573539a1ccce6372fb8f9c70e3671ab8b5c56e297143891c46e1f70bb84dc18e0a704b821bf4df26f43791bc6dde6eeb76dbb0dba6d6b68db30d976cb3651b1cd85 else 0x88ac44a22310c884c42220b10488043fe1fd0fb87d43e21eb0f387443921c10de86ec3721b70da86cc3621ad0d3868c34219f0c3860c2fa05d02880e40660190098043edded6f647aebd71eb4f567aabd51ea6f507a7bd31e96f4a7a03bd1de6ef2778bbc1ddeeec) else (if page<6 then 0x9794b965b32bc959caae53f292948ca2a50328093cc9d24e7270937c9b64d7264931c98a4c124f91fc8f645f22d915c88a44322090fc87a43721a9074836411205900c7aa39d1c08dd46e63651ab8d4c6623251808bac5a229914b8a1c4fa25b126892c48a241117 else 0x14f8a7b53be9d94e5a71537e9b54d4a5a52ce9614aca545282923490a43d2128ed474a3951c68db464a31517a8b945ba2a50f2877439a1c50de869432a0fd05a829411a08501a7f13f29f64f4a68d34399ccce26693289904c5661930a9814bee5f52f4))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3390 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3390 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 54, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 182) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
  by_cases hh64 : i<64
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg182 : ∀ k : Fin 64, 3390 ≤ seedRef (182+k.val) ∧ seedRef (182+k.val) < 3790 ∧ seedMask (182+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (182+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg246 : ∀ k : Fin 9, 3390 ≤ seedRef (246+k.val) ∧ seedRef (246+k.val) < 3790 ∧ seedMask (246+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (246+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 182 ≤ i) (hi : i < 255) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  by_cases hh246 : i<246
  · have h := origin1Pg182 ⟨i-182,by omega⟩
    rw [show 182+(i-182)=i by omega] at h
    exact h
  · have h := origin1Pg246 ⟨i-246,by omega⟩
    rw [show 246+(i-246)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg255 : ∀ k : Fin 31, 3790 ≤ seedRef (255+k.val) ∧ seedRef (255+k.val) < 4190 ∧ seedMask (255+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (255+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 255 ≤ i) (hi : i < 286) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg255 ⟨i-255,by omega⟩
  rw [show 255+(i-255)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 3790+(i-3790)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-3790) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg286 : ∀ k : Fin 57, 4190 ≤ seedRef (286+k.val) ∧ seedRef (286+k.val) < 4590 ∧ seedMask (286+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (286+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 286 ≤ i) (hi : i < 343) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  have h := origin3Pg286 ⟨i-286,by omega⟩
  rw [show 286+(i-286)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg343 : ∀ k : Fin 40, 4590 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 4839 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (343+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 383) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg383 : ∀ k : Fin 15, 4839 ≤ seedRef (383+k.val) ∧ seedRef (383+k.val) < 4976 ∧ seedMask (383+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (383+k.val)-4839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 383 ≤ i) (hi : i < 398) : 4839 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4839) := by
  have h := origin5Pg383 ⟨i-383,by omega⟩
  rw [show 383+(i-383)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4839 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4839) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4839+(i-4839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg398 : ∀ k : Fin 1, 5054 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 5096 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (398+k.val)-5054) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 399) : 5054 ≤ seedRef (i) ∧ seedRef (i) < 5096 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-5054) := by
  have h := origin8Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5054 ≤ i) (hi : i < 5096) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-5054) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5054+(i-5054)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-5054) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg399 : ∀ k : Fin 16, 5096 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 5202 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (399+k.val)-5096) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 415) : 5096 ≤ seedRef (i) ∧ seedRef (i) < 5202 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5096) := by
  have h := origin9Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5096 ≤ i) (hi : i < 5202) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5096) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5096+(i-5096)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5096) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg415 : ∀ k : Fin 21, 5202 ≤ seedRef (415+k.val) ∧ seedRef (415+k.val) < 5306 ∧ seedMask (415+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (415+k.val)-5202) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 415 ≤ i) (hi : i < 436) : 5202 ≤ seedRef (i) ∧ seedRef (i) < 5306 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5202) := by
  have h := origin10Pg415 ⟨i-415,by omega⟩
  rw [show 415+(i-415)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5202 ≤ i) (hi : i < 5306) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-5202) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5202+(i-5202)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-5202) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg436 : ∀ k : Fin 9, 5306 ≤ seedRef (436+k.val) ∧ seedRef (436+k.val) < 5369 ∧ seedMask (436+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (436+k.val)-5306) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 436 ≤ i) (hi : i < 445) : 5306 ≤ seedRef (i) ∧ seedRef (i) < 5369 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-5306) := by
  have h := origin11Pg436 ⟨i-436,by omega⟩
  rw [show 436+(i-436)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5306 ≤ i) (hi : i < 5369) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (i-5306) := by
  simpa only [show 5306+(i-5306)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt11 (i-5306) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5369, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs383 : i < 383
  · by_cases hs255 : i < 255
    · by_cases hs182 : i < 182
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
    · by_cases hs286 : i < 286
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs343 : i < 343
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
  · by_cases hs399 : i < 399
    · by_cases hs398 : i < 398
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs415 : i < 415
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs436 : i < 436
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin11Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12]
  by_cases h : i<5369
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5369 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5369) hj
    change Sat f (wantedMask (i-5369))
    rw [q]
    exact outGood f good _ hj
