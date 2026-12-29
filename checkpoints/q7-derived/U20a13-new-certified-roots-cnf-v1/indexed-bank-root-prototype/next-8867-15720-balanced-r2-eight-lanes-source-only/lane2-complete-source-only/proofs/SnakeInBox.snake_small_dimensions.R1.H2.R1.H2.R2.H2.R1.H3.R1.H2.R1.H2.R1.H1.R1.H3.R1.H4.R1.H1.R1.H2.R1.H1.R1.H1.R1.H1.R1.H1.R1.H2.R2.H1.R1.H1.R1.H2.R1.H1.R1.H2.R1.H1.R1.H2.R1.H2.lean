import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x34012005, 0xc8044012005, 0x148044012005, 0xcdd02781300900450078012005, 0x94012005, 0x114012005, 0x4401a005, 0x26005, 0x6402a005, 0xd402a005, 0x1a80a404a005, 0xdeb81f40a004d01e00c005a005, 0x10e831814c096047022010e006, 0x110031814c096047022010e006, 0x4400600200088038018008, 0x30010005002080f00700300100044018008, 0x4400a00300100044018008, 0x4600f202000c8058028008, 0x36fa0f807901c80b00350100064028008, 0x4600b00380100064028008, 0x9402a00d003801800a4048008, 0x490090044014009, 0x112009, 0x43206a01d00b805800a, 0x1d600b, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0x27807c02200f, 0x2780bc02200f, 0x11e00f, 0x19760490240024010, 0xcbb0240114010, 0x8403e011, 0x104042011, 0x184042011, 0x28813c09a011, 0x38814409a011, 0x30814409e011, 0x38814409e011, 0x3881840a2011, 0x2f011803c81c40d00570208080032014, 0x9a01d007803801a80c8048014, 0x12e017, 0x19ba04f026003c018, 0x67983300b504f821c050018, 0x19e605c82d4050018, 0xcdd65dc130018, 0x66e0130018, 0x8403e019, 0x104042019, 0x3c80e406a019, 0x3c8104072019, 0x3c81640aa019, 0x3c81640ae019, 0x132019, 0xfc07601b, 0x13601b, 0xcf02f814009f04d025811c01e, 0x6781bc0be04f825811c01e, 0xcf037817c0a004f826812c01e, 0x66e013c01e, 0x49e01e, 0x2080fc05e01f, 0x3f810407e01f, 0xa0020008203e01e00e0060020, 0xa0030010004101e00e0060020, 0xa0030010007d02080f8060020, 0x5001720b10400104078020, 0x1b2207583401800800278134082020, 0x7a021, 0xba021, 0x337409804802280c2021, 0x2aa14809c04cc25812705f01f808003e81d00e2021, 0x19b804f0240114021, 0xeb04f0260120021, 0x142021, 0xd403a01700a90530290110028, 0x6798150028, 0x4b2028, 0x3c80e406a029, 0xf807581c40d2029, 0x1b5007581c40d2029, 0x1b5007581e40d2029, 0x7482c4152029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0xd3702e815c0ac03f80fc06e02c, 0x3e81c40da02d, 0x3f80fc06e02f, 0x3f810407e02f, 0xa0030010004101f00f0070030, 0x3f010007d03a01c40d806802e0140078030, 0xb802000f2071033814009e030, 0x101075838418207c038814009e030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00a0030, 0x5c010007103701b00d0030, 0x162031, 0x166033, 0xda02f01700b50590290128034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x1b23cf383ac1c20b505002000f206802c0100070035, 0x3c8104072035, 0x1f407a035, 0x5e00fa0790340160082035, 0xbe03f010007d03881940b8035, 0x1babd656a741c20dd04001d00e2035, 0x3e81e40ea035, 0x5a82cc14a035, 0xeb06002d8080036, 0xdb03d817c0b805b829812c036, 0xcf383ac16c036, 0xd3703ac16c036, 0x4ce036, 0x3f810407e037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x5e010007903b01d00d0038, 0x2aa138099c082039, 0x172039, 0x3595a4106002e808003a, 0xd37690417403a, 0x3f81f40f603b, 0xbe03f010007d03a01c409a03c, 0x375629013809984b024e0be03f81f808003a01700a203c, 0xbe03f010007d03a01b00b803c, 0x1f408203d, 0x15509c008203d, 0xbf03f810007f03b01b80bc03e, 0x3f81ec0ee03f, 0x17e03f, 0xe004001820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081e40e2041, 0x6082fc162041, 0x808304162041, 0x9c0182041, 0xd4e69b4190048, 0xd6569bc190048, 0x38814409e049, 0x3881a40ce049, 0x3c81a40ce049, 0x3c81c40d2049, 0x3595a9b067033009c04c, 0xe603b01b80d0066832811804c, 0xe603b01b80d0066832818804c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x38814409e04d, 0x1f40ba04d, 0x3881b40ca04d, 0x3e81c40da04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3881840a204f, 0x3881bc0a204f, 0xd0a03c01d607f03e81bc0da04f, 0x3f81c40de04f, 0x1ac906b03500ac054, 0x5e010007903b01d00d0058, 0x1b2059, 0x6eac1f808003e81e80e805c, 0x17e07f01fc0fa07603a81b80da05e, 0x1be05f, 0x1bab08003ac1c20d806802800f8060, 0x6eac1fa0eb07083701a00be050027c0fc060, 0x6b242000ff07b03ac1ac0d406802800fc060, 0x45a10007903841b00d0050027c124060, 0xf004001c20dc06b8340140060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0xf004001c20de06e0340140060, 0x522060, 0x4081e40e2061, 0x8083841be061, 0x21803901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1b40d2065, 0x3c81c40d2065, 0x3e81c40da065, 0x1d40da065, 0x3c81c40d2067, 0x3f81e40ee067, 0x1d2069, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0xdbf6d441e0070, 0x4081f40f2071, 0x4081fc0f2071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0xdeb6ea41f807c, 0x6eac1f807c, 0x6eac3fc100075837817c07e, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x548264112087, 0x31c11e087, 0x126087, 0x6601b00b80500264128087, 0x66016a0a9050026412c087, 0x4f826412e087, 0x5b826412e087, 0x6b82dc12e087, 0x31c12e087, 0x6601b00b70548280132087, 0x6601f20d805a8280132087, 0x5b82a414e087, 0x31c14e087, 0x6b832418e087, 0x6601700a004c8258128088, 0x7201d00d8068032418c088, 0x7482c4152089, 0x1d608b, 0x12a08d, 0x13608d, 0x31c0ce057027812008f, 0x6c01e00b105702b0150090, 0x6c01e00c005882b8158090, 0x11083ac1bc0dc06b0350134092, 0x8841e40e106f835013e092, 0x2d4132095, 0xdb03d817c0b805b82c814c096, 0x13306d817c0b805b82c814c096, 0x13306d81ec0b805b82c814c096, 0x8741ec0de06c035c18c096, 0x384142099, 0x5c82dc16a099, 0x6082e416a099, 0x708364192099, 0x7083641aa099, 0x7c83841b2099, 0x6f81fc0c005f82e815c09e, 0x49e09e, 0x6082fc16e09f, 0x7f830417e09f, 0x7f83841be09f, 0xf004001c20de06e03601a00a0, 0x3841820a1, 0x7482c41520a5, 0x7482c41520a7, 0x7482e41620a9, 0x7883a41620a9, 0x1d60ad, 0x1d60af, 0x80830417e0b1, 0x8083c41820b1, 0x9c42020b1, 0xd903ac16c0b3, 0x30417a0b5, 0x3f417a0b5, 0x4ce0b6, 0x1d60bb, 0x7f83dc1be0bf, 0x93c1be0bf, 0x4e20c0, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x74832418e0c5, 0x6a83341920c5, 0x7483641920c5, 0x7483641920c7, 0x3dc1ae0c7, 0x7a01f00f007483981c80c8, 0x7083641aa0c9, 0x7083641ae0c9, 0x1d60cb, 0x3841ba0cd, 0xd6483681ac0d4, 0x3ec0fe07c03dc1cc0d6, 0x7f83841be0d7, 0x7f83841be0db, 0x3f41c20dd, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x422111, 0x432111, 0x37ae111, 0x37ae119, 0x37ae129, 0x412135, 0x410141, 0x418141, 0x420141, 0x37ae141, 0x410171, 0x418171, 0x422171, 0x430171, 0x37ae171, 0x41a179, 0x420179, 0x37ae179, 0x41217d, 0x37ae17d, 0x37ae17f, 0x43a18f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x4521a9, 0x4401b1, 0x4481b1, 0x4521b1, 0x4421b3, 0x4421b5, 0x43a1b7, 0x43a1bf, 0x4581c1, 0x4621c1, 0x4421c5, 0x4521c9, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x4381e1, 0x4401e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x44a1e9, 0x43a1f7, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0xd6481f40ba056, 0x8841d60d4068033419004c, 0xdeb81f40f20710340194088024, 0x220050018004401c008, 0x37561fc08003ac1c207c, 0x2aa0a003000fe04101a80a4040011, 0x19b804c0240114021, 0xd4ee9bc4b20eb07081c006a005, 0x353a1cc075834018804c, 0xd6483e010007d03b01a0070035, 0xd656a7419c0300100044018008, 0x44009e0300100044018008, 0x8743901c407583841ba0d80680324110087, 0x1d60e9070834019c0b505882a0120087, 0x1550a404e025807e02000fe07d03c81c40d004f018008002200c, 0x3755a6e08083e01e00eb07083040d0061027810006a030010005002200c, 0xd6407301d60dc06a834019204c, 0x1a6e0db03d81d60be05c029812c036, 0x37561fc075838410007f03c81a006e035, 0x1d60e9070834019c0b50588264120087, 0x2200eb06703201300710180080022005, 0x1f20eb07483841a00ce05a82c4120087, 0x1a6e0a003ac18008001c00d4060020, 0x33ce2700a003ac18008003c80c0040019, 0x8083e01e00eb070833816a0b104c024010e068, 0x359025808003e01e00eb070834019c098048021c0d0030, 0x28011808803ac19c0c004001f40f20300100064022005]
def ts : List Step := [⟨0x36460eb067030013008003e81e40e20680180080022005,26,0x5d018300bc001c0030028031602840bb012c02e400c40cd8008024e04a00bd813002fe04c809b8138027c050c0c0017c⟩, ⟨0x6c8c2000f0075838419c0c0058826012008003c81a0040005,21,0x19802e400c00b88021033806140b4815101d80444082810601ce05cc0968064018604f80c0017c⟩, ⟨0x1e107583a41b80d0066832414c096047022010e04c,10,0x8a8097001c05700b00161025204740008000⟩, ⟨0x46022010007583a41c20d0067032414c0a0044021c0f20710180080032011,28,0x2b8003c04c0118022e02c80cf011e012a0098014801f00580048008018c0026000c0050129023a05ec0980175025c00040040000⟩, ⟨0x364610007583a41c20d0067030414c098044021c10007903880c0040011,41,0x16e01a405a007e80fe030a00b406a00bd003a029405d001b00c0018402f0028014205d809601720062067c0ca8008024e04a00bd813002e604b40bf81320000030409b8138028606000be0100⟩, ⟨0x6b273ce21d07583841b00d406302d414008704001f40f2068033810006a019,19,0x374079812100e6035005300770180033401b803600f201a40378034028c06000be017a⟩, ⟨0x1ac9cf389c043a1c00da06c82000eb07083601a80c606082e016a0a404a021c10007d03c81a00ce019,13,0xfc01f604280b7806600ce0684043808e026604ac080010b⟩, ⟨0x35939e708003ac1d20e106c03401920c105c02d41620a404c024010e08003c81c40da0600260080032009,64,0x1fc034806a000500b6010002b0039003806040150042006a0208046008a0344045808a80e8012e025805d015902dc05700aa815400b2060c0b2816002c202b005980e7024e04a0094811d02e604b40bf813200c8030409c013e028c06000be017a0200002808f009a02f604c00bb012c000400180038000⟩, ⟨0x1ac9cf384001d60e907083401920c105c02d41620a404c024010e08003c81c40dc0600260080032009,44,0x14e02a806000d4017404880558183016806140b1816c02ba057808f81890236047008b80a80346001c0030127025005fc0990000028c05240800063018201900a1818002f805e808f009a02f604c00bb012c⟩, ⟨0xeb07483841b00d006702d416209004382000a2020,91,0x10401e80d2008400d4041008c011403b80d1011601d003a404b8096017403a806b815902dc053c0a5015c02aa055005e819e02ca05800b080ac016604180938128025404a408e817f0264036009f010000c6050c08f009a0058004c0d2009001220288051809c014205d8096017b026005c80b88103020204e00c0017c001400c001081a0033a030c067817a0334014002a8199032c041006080e60204063803200e7032805cc0968000⟩, ⟨0x7583a41c20d006702d416209004382000a2020,68,0x22002d0043816f02c60564045015d02be00d40338189002a005008b80a8034a069008f009a01200288051809c012204a8066013302560404081812f027006000be0100021600280180173025a02840bb012c02e405c401081a0033a000006180cf02f4066802800550332065808200c103280398081018e00c8039c0bd8130⟩, ⟨0x3ac1d20e1068033816a0b1048021c100020,64,0x23e048809080ff022e045804b811a02c805740b3016c02d605a8091809a030a034406a009e017a029405d006000c201780d300a102ec04b00b9017100420680080019d01ce049c0940129023a05ec098017f0264000008100e6019e030c0a1818002f805e80cd0199032c06500280055020806380608064⟩, ⟨0xeb04c0240082021,7,0xc001080330046039c0b9812d⟩, ⟨0x1b23d4e89c01d60e1068030413e08003c81c40d006002780c0042011,29,0xad01fa034403700d4017c02f403380a5017405bc030006100bc00fc0140022024e04a0099812b02f604c00bf8132028606000be004d⟩, ⟨0x1d60e9070834019c0b5058824010e080,58,0x3c007301a803f007e808702b0062805780ac015001a401a006702de00fc0190030004206a40858088011406a00508176025805c80c38049009801340d3810501ce04a8099812b02f604c00b9812d01b0040c067817c018605e80cd0199032c0650028005501820190082018e⟩, ⟨0xeb07483841a00ce05a82c4120087,47,0x43c057011b010e02d005800ac020003b008d015902c8054c0b3016d02d805ac0b5010c0246061406880d40116031806380b60354030c0be00cf02f406680cc819603280140081810400aa06380608105020c049c0940064⟩, ⟨0x2020f907583841800b50588264120087,9,0x15301d8053809200e001f2041408300f4⟩, ⟨0x1a6e07f03f01d60c005a828013208704001e40d004f01e00d4060011,44,0x2ac03c80a5806501c2037006f802f009e00ac03a0075019a001000300a800d001e40c6006c00de04d40a2013a01a0034c09e813c027604f80cb806a019405f409880cc025400e00960008004602240058000⟩, ⟨0xd3709c02020f807883ac1c20d006002d4132087034013c060011,50,0xf801b0078053c01380b7029602d401700db013600f801f807a0082021802800430088061809f013701a203500c00046019003380d6806702e004d00930125025403300be8131007003d006a8172025800200000083026604ac0118089⟩, ⟨0x37afa9c0cc03ac1c20b104c825010e0800278104078011,16,0x1ee023c06c8017008a063009f0137003404b8004806401e800200000023⟩, ⟨0xcf303001720b5040014008203c0180060022005,6,0x20011005e01ec0040023⟩, ⟨0x35900f007583841a00c005a82c4132090043820009e03c,39,0x60807c00f701b206c0014009901880118065817c030006bc0a6815202a203b00828106025404c40660175025c019001c00f401de008c044802002e205c8096017602f0002400000d8⟩, ⟨0x6eab59027008083f81f80f807583a01c20d006002d4132087034813c060011,87,0x434078009b01f403ec05a80ee016e048007680e301c4037807480e5032202580ad816702ae05580ae014e0296053006c80f700ca023c0158017000c063003781350274034006b013d027604f8017804f00a004780cb8054013201a80bf00460190032c0be0106021c04a0094811d003405d409700ca02fa04c4066012a01b0002401c00f401de035409600080106008c044817602f0002c0338170026804cc0958000⟩, ⟨0x1ac808083ac1d00e1068030016a0b104c824010e04f,62,0x8c812001ca01c807b80e101b6023c03a003e02b6059c0ab00170030013c03b0041010c05380a580450318061802201af027c04dc06a00d1030006c80338170026806b80930125036206b00118083011204a000d012e026604ac03200ef01aa0424004002002e205c8096017602f0002406c0000⟩, ⟨0x2000fe07903a01c40d005002780dc06a030,5,0x141028a018403400a5⟩, ⟨0x6d402e00eb04001f40f2071034014009e030,10,0x5e80b900c00178093812802f205dc0ba812e⟩, ⟨0x6eab4dc27008083c01d60e106081a009e0400180080022005,33,0x400a006300c7813601a605080a181b500be00a005a80c402fc064006400cb019405f409880cc0254035400401120228002c03381700268044c099812b⟩, ⟨0xd4e09c02020f007583a01c20d006082f817009904a021c0d004f02000c0040011,50,0x3080a50050031006481930324048007180e201bc03940ad816702ac05a40a7014b0298036407b808f002e00600c60143026e03500c001b6025004a809880cc003404b800480f401aa05d800400000224045003381700268044c099812b⟩, ⟨0x1baa07c03c01d6069,17,0xb9017802fc062017e0190032c0938128025403300be813102f205dc0ba812e⟩, ⟨0x35902ac13809984b02210f003ac1c20dc06c03401920a0049014409e011,12,0x1f6026c07700b1016a06440138025025404cc095815c⟩, ⟨0x359027008083c01d60e807083401820be05a826410e04f02000c0040011,73,0x9d0038064401d00ee007800ec01f001d003606e408680f000e0048002700e301c4035c06f00e5031a05880ad815002ce05580a7815c02b405340a7014b0298036407b804f00a0023c002001700300630035813701a206000dc01b7025004a800d012e01b0002407a00ef02e404b00bb0178001003d808901140016019c0b80134022604cc0958000⟩, ⟨0xdd509c02020f0075838418206802780c0042011,50,0x280051009401e403a80c0036802e40a2014701a602f40a0013f028601740da806f00be00a0062017e0190032c0938128019405f409880cc025405e40bb8175025c0354089011400ce05c009a0113026604ac0238048016a009001f8022⟩, ⟨0xd3706642f00f007583a017c0b805a82c4132096048021c10007903a01a006c035,19,0x144027007900e00334078819201c20358075815302a005580a7014b020a041803a8074⟩, ⟨0x1a6e0bc04a01e00eb07402f81700b5058828013e099048021c10007f03e81e40d0035,19,0x58028800c0008036801701bc00d001bc0320038004005c40b9012c0012000006c00db⟩, ⟨0x34dc10107583a01c20c105a82c413209004381a009e021,40,0xc2029401400c4019206f40a30143027203500688180037604a809880cc00c803d006a802002e2002400000d801ec044808a01070210019c0b8013402260424099812b009605c809600e7⟩, ⟨0x6df359017c0b803f01e00eb070834016a09f04c821c10007f03e81a40c005c02780d4060011,36,0x1dc02c40c880f7023c023c04c816202b8024804f814d029802e4031002e00da02940140053018805f80938128025404c40bc817702ea04b806c003801e804b00bb0178⟩, ⟨0x6f5f6a1ac807f03e01d60e8070834017c0b805a827c13208704001fc0fa07903701a40c806002780f0060011,52,0xb0003401281920322021009000ee0156038c07100b101ca063407b816202b6059c0ab015c02b4023c0a6814e0296053006b00c0012600b802780b900a80414083010e024e04a0095017902ee05d409700d8000000e007a012c02ec05e006d8149⟩, ⟨0x6b202020eb070834019c0b50588264120087,89,0xab010801e0058816200b401d408f014d01ee006404d8099017000b8028008f00b201fc02f0052012800a006281c0014805d003e80bb00fc0204054806f019206fc0a48148028603500688180037006f801f80b5004400900258048008e06e803381700268042004681070228044c08900f6036600800b88172025805d80500178021c039c09500c2019800680990133025605d409700d80012000003201ab007003d006a8109⟩, ⟨0x14006002000f204101e00d4060020,2,0x350043⟩, ⟨0x1a6fcf309981fc0f807583a01c20d005b82d413209604380d4022009,29,0x12001e4038c03800e5009c056c0a8016702ac038407b814e0296013c04800e40008005c00c0128003405ec0980009000003d007780f5⟩, ⟨0x28011007f03e01d60e8070834019c0c005a826412c09004382000f203c01b00d4060020,19,0x63005081c3001000800b8817202ec01c40440089038404140bd813001b000240000075⟩, ⟨0x375627007f03f01f00eb07403841a00c005a826412c08704001e40e006802780c0042011,44,0x3c015c0c2000d02e8070c04d808000f801c4044003f016a06200bb0023004400900d68105020c04380bd8130000003d009b814800d601d40340146030001f8054804800de019c0b80134026604ac06880d4⟩, ⟨0x1780a0030010007f03d81e40e806802080f006a030,4,0x10a017003c806a⟩, ⟨0x1bab13803f81f80f807583a01c20d0067030016a09904b024010e08003c81c00d0030,32,0x4007140b880a102e405d80440089038c02a402401c400d004140bd813001b000240000137027c05180c000d400d601bc0338170026804cc09580d1⟩, ⟨0xd4e88843c00eb07083701b00d0064831414009f049014409e011,9,0xee022c02c404d0027004a04a80bd8130⟩]
def os : List (Nat × Nat) := [(412,0x36460eb067030013008003e81e40e20680180080022005), (413,0x6c8c2000f0075838419c0c0058826012008003c81a0040005), (414,0x1e107583a41b80d0066832414c096047022010e04c), (415,0x46022010007583a41c20d0067032414c0a0044021c0f20710180080032011), (416,0x364610007583a41c20d0067030414c098044021c10007903880c0040011), (417,0x6b273ce21d07583841b00d406302d414008704001f40f2068033810006a019), (418,0x1ac9cf389c043a1c00da06c82000eb07083601a80c606082e016a0a404a021c10007d03c81a00ce019), (419,0x35939e708003ac1d20e106c03401920c105c02d41620a404c024010e08003c81c40da0600260080032009), (420,0x1ac9cf384001d60e907083401920c105c02d41620a404c024010e08003c81c40dc0600260080032009), (421,0xeb07483841b00d006702d416209004382000a2020), (422,0x7583a41c20d006702d416209004382000a2020), (423,0x3ac1d20e1068033816a0b1048021c100020), (424,0xeb04c0240082021), (425,0x1b23d4e89c01d60e1068030413e08003c81c40d006002780c0042011), (426,0x1d60e9070834019c0b5058824010e080), (427,0xeb07483841a00ce05a82c4120087), (428,0x2020f907583841800b50588264120087), (429,0x1a6e07f03f01d60c005a828013208704001e40d004f01e00d4060011), (430,0xd3709c02020f807883ac1c20d006002d4132087034013c060011), (431,0x37afa9c0cc03ac1c20b104c825010e0800278104078011), (432,0xcf303001720b5040014008203c0180060022005), (433,0x35900f007583841a00c005a82c4132090043820009e03c), (434,0x6eab59027008083f81f80f807583a01c20d006002d4132087034813c060011), (435,0x1ac808083ac1d00e1068030016a0b104c824010e04f), (436,0x2000fe07903a01c40d005002780dc06a030), (437,0x6d402e00eb04001f40f2071034014009e030), (438,0x6eab4dc27008083c01d60e106081a009e0400180080022005), (439,0xd4e09c02020f007583a01c20d006082f817009904a021c0d004f02000c0040011), (440,0x1baa07c03c01d6069), (441,0x35902ac13809984b02210f003ac1c20dc06c03401920a0049014409e011), (442,0x359027008083c01d60e807083401820be05a826410e04f02000c0040011), (443,0xdd509c02020f0075838418206802780c0042011), (444,0xd3706642f00f007583a017c0b805a82c4132096048021c10007903a01a006c035), (445,0x1a6e0bc04a01e00eb07402f81700b5058828013e099048021c10007f03e81e40d0035), (446,0x34dc10107583a01c20c105a82c413209004381a009e021), (447,0x6df359017c0b803f01e00eb070834016a09f04c821c10007f03e81a40c005c02780d4060011), (448,0x6f5f6a1ac807f03e01d60e8070834017c0b805a827c13208704001fc0fa07903701a40c806002780f0060011), (449,0x6b202020eb070834019c0b50588264120087), (450,0x14006002000f204101e00d4060020), (451,0x1a6fcf309981fc0f807583a01c20d005b82d413209604380d4022009), (452,0x28011007f03e01d60e8070834019c0c005a826412c09004382000f203c01b00d4060020), (453,0x375627007f03f01f00eb07403841a00c005a826412c08704001e40e006802780c0042011), (454,0x1780a0030010007f03d81e40e806802080f006a030), (455,0x1bab13803f81f80f807583a01c20d0067030016a09904b024010e08003c81c00d0030), (456,0xd4e88843c00eb07083701b00d0064831414009f049014409e011)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 412 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x205902480a4001fe0f847aa3bc1db0ed07563a81cd8e547243901bd0dd46d23661840c105ae2d616a8b4c5a22bd15e0ae056229d14c89d84e821710688243f21e40d406503061810ba05a02cc15e09104841c80cd05502a013c07703481980ca05f02f0174058029 else (if page<2 then 0x3b19d50e9074039f1cc0e487043811be8dde6e83739b80da66c735e1aecd666a93539a58d2269034619d8cc865331798b8c5662a3131894c3a6183031810bd25cc2e016dcb5e5a02cf1670b0056c2b5955c9a64cc265131c98c4c225891ec8e2467231118086041d else 0x530a9594aaa51528290d484a4051c2871436a0d504281d40ca054fd27813bc9dc4e5a6f13489884b8251521e90e482240d1fe8fe46e23691b28c8463230d1848be45ea2b511286c435a1a90a884d4262018ffe7fe3f19f58f9e7cc3e49e9cf467913be1de4ed8765)) else (if page<5 then (if page<4 then 0x7073825bfcdfa6f837a1b8cdbf6ddb6b5b58da66bd35ddaead746afb4ada4ccee675b311946ca263eb155862c175feafe17e6bed5f5af957c8bde5eeaf617aebd45e12ea56f0b5e5aead51664b315772bb15d0ad55662b2d594ac9560ab0157cabd55daa4d4eca68 else 0x8ab44061fd0fd87e438a1a90ba856c2b215509884a41e60ef07683ac1ce0e507183741b60d705d82ac10207f03e816c09601d0087fb3f45f82fa97d3be75f2ef8e7bb3dc5ed4f607afbd79eb8f507a6bccde04ef37793b89db6ecf7673af1d4ae6f736b931c60e16) else (if page<6 then 0x959caca5632b0955caaa5512a6952ca9254529e94bca5652727b93549724b725a92cc9624af25692248a244b224911c88a443220903c81a40b2038fcc7ae3d31e88ef474a39b1c78e1c70a3831bd8d446963491a38d1464230717c8bbc5ba2d716a8adc56a2b1157 else 0xa95d4aaa53527a92548aa2f510a83d41aa09500a7e53ce9bd4c2a5fd2de8e5447a22d03272537e9834bfe5f92b7))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 1, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 4792 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 385) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg385 : ∀ k : Fin 3, 4852 ≤ seedRef (385+k.val) ∧ seedRef (385+k.val) < 4916 ∧ seedMask (385+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (385+k.val)-4852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 385 ≤ i) (hi : i < 388) : 4852 ≤ seedRef (i) ∧ seedRef (i) < 4916 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4852) := by
  have h := origin2Pg385 ⟨i-385,by omega⟩
  rw [show 385+(i-385)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4852 ≤ i) (hi : i < 4916) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4852) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4852+(i-4852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg388 : ∀ k : Fin 2, 4976 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 5030 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (388+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 390) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5030 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4976) := by
  have h := origin4Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5030) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg390 : ∀ k : Fin 1, 5081 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 5141 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (390+k.val)-5081) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 391) : 5081 ≤ seedRef (i) ∧ seedRef (i) < 5141 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5081) := by
  have h := origin6Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5081 ≤ i) (hi : i < 5141) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-5081) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5081+(i-5081)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-5081) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg391 : ∀ k : Fin 1, 5141 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 5190 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (391+k.val)-5141) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 392) : 5141 ≤ seedRef (i) ∧ seedRef (i) < 5190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-5141) := by
  have h := origin7Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5141 ≤ i) (hi : i < 5190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-5141) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5141+(i-5141)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-5141) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg392 : ∀ k : Fin 2, 5190 ≤ seedRef (392+k.val) ∧ seedRef (392+k.val) < 5241 ∧ seedMask (392+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (392+k.val)-5190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 392 ≤ i) (hi : i < 394) : 5190 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5190) := by
  have h := origin8Pg392 ⟨i-392,by omega⟩
  rw [show 392+(i-392)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5190 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5190+(i-5190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg394 : ∀ k : Fin 1, 5241 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 5310 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (394+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 395) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5241) := by
  have h := origin9Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg395 : ∀ k : Fin 3, 5310 ≤ seedRef (395+k.val) ∧ seedRef (395+k.val) < 5357 ∧ seedMask (395+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (395+k.val)-5310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 395 ≤ i) (hi : i < 398) : 5310 ≤ seedRef (i) ∧ seedRef (i) < 5357 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5310) := by
  have h := origin10Pg395 ⟨i-395,by omega⟩
  rw [show 395+(i-395)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5310 ≤ i) (hi : i < 5357) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-5310) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5310+(i-5310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-5310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg398 : ∀ k : Fin 14, 5357 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 5420 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (398+k.val)-5357) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 412) : 5357 ≤ seedRef (i) ∧ seedRef (i) < 5420 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11) (seedRef (i)-5357) := by
  have h := origin11Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5357 ≤ i) (hi : i < 5420) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11) (i-5357) := by
  simpa only [show 5357+(i-5357)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt11 (i-5357) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5420, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs391 : i < 391
  · by_cases hs388 : i < 388
    · by_cases hs385 : i < 385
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
    · by_cases hs390 : i < 390
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs394 : i < 394
    · by_cases hs392 : i < 392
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
    · by_cases hs395 : i < 395
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs398 : i < 398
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
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<45) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<45) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12]
  by_cases h : i<5420
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5420 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5420) hj
    change Sat f (wantedMask (i-5420))
    rw [q]
    exact outGood f good _ hj
