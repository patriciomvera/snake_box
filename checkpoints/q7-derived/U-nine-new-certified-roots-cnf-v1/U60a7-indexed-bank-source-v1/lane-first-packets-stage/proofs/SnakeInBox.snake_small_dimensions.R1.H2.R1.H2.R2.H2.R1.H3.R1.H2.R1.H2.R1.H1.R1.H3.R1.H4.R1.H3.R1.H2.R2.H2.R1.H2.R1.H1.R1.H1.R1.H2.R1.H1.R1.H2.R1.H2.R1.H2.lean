import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x1680a404a006, 0x1a80a404a006, 0x11404a006, 0x361625c07303901c00a803c81a0052006, 0x6f5c0a002f0100030010007, 0x5200ce06102480a4032007, 0x3380a404e007, 0x33812408e007, 0xdebe6340c204f0180038018008, 0x6f5c0c204f0178080018008, 0xdeb81840be04f01780b4040008, 0x37afb0ad4d09602000f907883a01a00b605182040e004101f80e0060008, 0x32009, 0xdeb82a40c2009, 0x13405a00d, 0x5802980e0066021810006c030813c09a00f, 0x6798130018, 0x492018, 0xa0030010004101e00a4040019, 0xa003000fe04101a80b4040019, 0x6bd358fa1311087e023010007f83e41d00e507003601700990430180040019, 0x218042019, 0x6f5c15808604081f40d004101a80b4052019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x9402a00f20710338184052019, 0xa0030010c08003f810406a019, 0x2300980308154070019, 0x25c0700164072019, 0x308164092019, 0x3c8164092019, 0x3081640aa019, 0x3c81640aa019, 0x3081640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0x679803c01c, 0x4900e0060010407a01d, 0x353425c0a003001720a905182000b204101c00a404001f, 0x6f5c1800b404c021808203701a80b4052020, 0xa0030008203e01b80d405a020, 0xd4d05001800b403f80e005a020, 0x25c12405001c00c0040010405a020, 0x37ae0c004c02180fa04101c00dc06a020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0xd4e68fc2800c004000f8070020, 0xd8583a41800a90430104070020, 0xe407003000c8021, 0x4a015006801800a404c024, 0x2500a803400e0052024, 0x14a025, 0x4a014603801a80b4052026, 0x4a015006801c00c0052026, 0x3380bc052027, 0x3380dc052027, 0x19c08e027, 0x19e8054028810c028, 0xcf302e010c028, 0x6a01d00b80548290110028, 0xd403c41ca0b805682a4110028, 0x6a01e20c90548298148028, 0x2000f907a03a01b00d105c02a4148028, 0x6798150028, 0x4b2028, 0xc405a029, 0x6f5c13008602c00d4060029, 0x1bd712e03001300860300160060029, 0x960062029, 0x4b8128054019c06e029, 0x4b80e00408104072029, 0xdeb89941800980430200082029, 0xb803c0100071036019c0a0029, 0x15005c010007f038819c0a0029, 0x6c2f47e0e006401a40c0029, 0x3881a40ce029, 0x3c81a40ce029, 0x25c0bc038010007903b01d00d0029, 0x28c0d2029, 0x3617a3f07c03200d2029, 0x1b670f803e41e40f10760340152029, 0x960152029, 0x3e41e40f107503a019a0bc05682900e002c, 0x25c11083f01d80ad055028413802c, 0x96014602c, 0x6b01d80bc05682a814802c, 0x72836019a0c905e02b415202c, 0xd0a679c15802c, 0x684815802c, 0x6a6815802c, 0xd0a679c16202c, 0x4ba02c, 0x6a682800c001b80d405e02d, 0x1c406202d, 0x97006202d, 0xd858300146072030810407002d, 0x1b67cc68500180080039010407002d, 0xcc6850018008003f810407002d, 0x3e810407a02d, 0x1a400a003e41720a9040018408202d, 0x3881b409a02d, 0x34241ae05f028c13e02e, 0x7f83e41e20b805b82bc14602e, 0xd0a679c15c02e, 0x684815c02e, 0xa804c8258124033819802e, 0xa804c825812403c41a202e, 0xa703380ce05e028013c08c02f, 0x82031, 0x35380f90548218080034, 0xc005a0218080034, 0xda03f41f20b805a82b4146034, 0x11083f81f20b805a82b4146034, 0xd20684c168034, 0x68f8168034, 0x6a68168034, 0x4ca034, 0xbc02000f20760308154070035, 0x2300980430160070035, 0x3e810407a035, 0x3481a130db03d81ae0be05902a4132036, 0xd20684c16c036, 0x68f816c036, 0x2300980430160070037, 0x3f81f808602080fc07a037, 0x3c81dc0ce037, 0xc0054028c080038, 0x1a4012c050016c0b404001fc082038, 0x23009804301840ae038, 0x4b80e00600164082039, 0x9240b2039, 0x5482180f2039, 0x6002180f2039, 0x172039, 0x1b66d8589601720a904301f408203d, 0x17a03d, 0x17e03f, 0xcc0600218098040, 0x9702300e004c02180b0040, 0x1c80e006002180c0040, 0x26412e09200c0040, 0xf806002180f0040, 0xdb3030010c040, 0x4b8248070030410c040, 0x1b67d4e0284132040, 0x36ce1c007903c41820b805782b4140040, 0xd4e68fc180040, 0x6a68180040, 0x4081c40c2041, 0x1b9307c02040c2041, 0x1b6704081c80e2041, 0x1b6704081e40e4041, 0x4b80f904302040fa041, 0x1b0b0780380102041, 0x1b0b07c0380102041, 0x6082f4172041, 0x808304172041, 0x960182041, 0x29006802c0140092044, 0x29006802c0140092046, 0xd6468fc2900ce06401a00b0046, 0x33813c092047, 0x1a40ce047, 0x1a9c064028810c048, 0x3c81a40ce049, 0xd646a6c19804c, 0x1840a204d, 0x6c2c2e00f807803800c004d, 0x5c01e008003e81c40d004d, 0x3e81c40da04d, 0xd646a6c19c04e, 0x1c40c2051, 0x3591a9b12c02340c2051, 0xa84102051, 0x1ac8d4d8338198051, 0x1a2051, 0xe006a02180c0054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6b241a8054, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x35340f806002180c2058, 0x510218100058, 0x600218100058, 0x1b2059, 0x1b0b07203800c8060, 0x7303901c007e03e01c80d4060, 0x1f00e607203800f0060, 0x1b0b07e03800f8060, 0xdb3038010c060, 0xdeb038010c060, 0xd1f8380146060, 0xd858380146060, 0xdb30380146060, 0x2a012e03e4172060, 0xd8583cc1c0060, 0x6bd41c0060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0xdeb6c2c1c0060, 0x1b0b08083e41e2060, 0x36ce0f204081c80e2061, 0x1b0b05182040e2061, 0x36160e607202040e2061, 0x1b9307c02040e2061, 0xd7a82040e2061, 0x1bd6dc982040e2061, 0x1bd6dc983e0102061, 0x36160f803f01f00f0064, 0x6bd41c8064, 0xce065, 0x1ac8d4d85c01e80f007403941b00c906202b414808804001c40d0067, 0x1dc0d2067, 0x12e01e40d2067, 0xd6067, 0x347e0f807801e00e0067, 0xe6067, 0x1ce067, 0x1a40d0984a01820b905b828810c068, 0x1b0b05181e40e2069, 0xa84102069, 0x1d2069, 0xf907903c41d80ea07403401780ad0550290118070, 0xd8589904b02480f804001f20f20788324160070, 0x12c07c02000f10740334160070, 0xf803fc1e20ec0740340160070, 0x2000f907a03c41d80e806c0340170070, 0x7c02000f107603a01a0070, 0xd9cec2c1e0070, 0x542070, 0x1b0b07c0380102071, 0xa801e2071, 0xdb381f80f8072, 0x1ea075, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x3cc10c078, 0xd1f83e0146078, 0x1b0b12e07201b00d00648310152078, 0x1b0b07c03981c8078, 0xdb283e01d6078, 0x36ca0fe07e03e01e4078, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1b67d85828c102079, 0x1f2079, 0x1b0b07303900fc07c, 0xd7a83e01c0081, 0x202081, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0xcc60248114086, 0x110828813a086, 0x6798144086, 0x6082dc152086, 0x6082e0152086, 0x3e41e6086, 0x3724086, 0x9603500e80548298148088, 0x9603500e805c02a4148088, 0x7201d00d80680324188088, 0x2a4132089, 0x970192089, 0x33cc08b, 0x33cc093, 0x492098, 0x304142099, 0x6bd4142099, 0x6082a4146099, 0x7c82a4146099, 0x12c06a01d00b805a82b4152099, 0x5c82d4152099, 0x5c82dc152099, 0x6082e4152099, 0x6082e416e099, 0xd484001f20e50680324170099, 0x7c8304172099, 0x25c1240380172099, 0x7c8364192099, 0x7c83641aa099, 0x679813c09c, 0x6b01fa0ec05802b414609d, 0x5e82d415a09d, 0x5f82dc15e09f, 0x7f82fc16e09f, 0x9703e20f207503a01cc0d806a83401920a2, 0x4420f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x14a0a3, 0x14e0a3, 0x2e01520a3, 0x1560a3, 0x6d81fe0f905f02e016e0a3, 0x3c41c20a3, 0x1ca0a3, 0x1d60a3, 0x1b0b08083e41e20a3, 0x1e60a3, 0x6f5b47e0a3, 0x35ea0a3, 0x6d9b6160a3, 0x8841e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x9641720a5, 0x4b20a8, 0x7e83941b00d5068032415a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x25c07c83801720a9, 0x3900f106c032418c0a9, 0x3900f906a83341920a9, 0x7c83c41d20a9, 0x1d60ab, 0x4ba0ac, 0x3c41620ad, 0x11083b01d00e506a831016a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x7e83c41da0ad, 0x6c81680b3, 0x4ca0b4, 0x7a83941aa0b5, 0x7c83dc1ae0b7, 0x7e02000f907a03a01b00b8, 0x12e03e41820b9, 0x13289701820b9, 0x26412e09201c00c0, 0x1c406a03301900c5, 0x6a83341920c5, 0x7283541920c5, 0x3d41ca0c5, 0x6b833c1920c7, 0x3c41a20c9, 0x12e03a41ca0c9, 0x7c83c41d20c9, 0x3c41a20cf, 0x7c83641ae0d5, 0x7c83d41ca0d5, 0xdeb6c2c1cc0e4, 0x7c83c41d20e5, 0x7e83e41ea0e5, 0x22107f03e41ea0e5, 0x1da0eb, 0x36ce0eb, 0x5420f0, 0x1b6708083e41e40f1, 0xdb383f81f80f2, 0x37ae119, 0x37ae129, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae161, 0x37ae171, 0x37ae179, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4521ad, 0x4401af, 0x4421b3, 0x4501b5, 0x43a1b7, 0x4581b7, 0x4421c5, 0x4401c9, 0x45a1c9, 0x4601c9, 0x4381f1, 0x4401f1, 0x4461f1, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x34259e7, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x36c9b0b, 0x37adbc1, 0x1a41, 0x1a15, 0x19e9, 0x6c2c1f20e905c02a4132086, 0x2000f407883b01d00e50680310148070, 0x640300090040, 0xcf387041820b805102180ce027, 0x6798540128054028c0ce038, 0x8c02d81520a304c02180b0038, 0x37afa9a15003e41800b9054828c10c02c, 0xcf303c010c067, 0xdeb679810c067, 0x4a015006803380e005a029, 0xcf3030410c067, 0x9402b415006803380b405200d, 0x679815a08603380b4052018, 0x248070028c13202c, 0x6a6f3cc0ad04301a00ce018, 0x35359e6054826410c067]
def ts : List Step := [⟨0x19e605682180ce018,65,0x6d001402c003580ac029a054005b00b4020e04e80a880b7017601dc0bb0190017403a0038016b014c03dc06f000d00c2041407900c30260029006b80e0030c06700c2019d028a021c0890108022000f002080420334066c008001101b603700920125030e04bc0b28168032c00c80cc012a0252065408000d5⟩, ⟨0x33cc0a904c82180ce019,16,0x17403dc01200f2018604c00c30184033a044006e012a025206540800198⟩, ⟨0x6c2c1800a304301e40c2019,4,0x174009007b8130⟩, ⟨0x37afa9bcc683c41800b905802a414609804301c8050019,50,0x780080158003803300cd00be054005380e2027404ec0bd017602d405ac01f8190003e01e00a28155025801bc09b808f034002d005b001d01040184061818603080490092812d030a061c097812902c005900b3000c00ac0108043810c⟩, ⟨0x37afb0ad4d09604900f907883001720a90518184040008,21,0xb00d800a802f00e800f801d00a2809601f604e009b813c00ca058802b0087030601b804a818b⟩, ⟨0x6f5f53598d12c09201e20c005c82a41460860390184040019,15,0x1900768024005e018c05c0097034401840820162001801580438095⟩, ⟨0x19e605682180ce028,39,0x2f4016807c005601d009c013701ea026403100c4034602540c181a10218067c04380560078010402100d901b6037007f010a021605880cb0032033004a8094810001aa04fc0ca819e⟩, ⟨0x67985400f905682180ce060,26,0x14807c00e804e009b8194033e04980c90161032c00c806a80c2003202340cc012a033c06900c20186018604a40ca8100⟩, ⟨0x1b67cc68a842800c005181c8082038,5,0x6200ac02600c000e8⟩, ⟨0x19e605682180ce060,29,0x14b00ba01240310099021802f80cf81a50324069800c808d0188036c06e00fe0214042c0950129032a04000b08162032c06600cf01a4⟩, ⟨0xd4d679815a086040019c08202c,23,0x9c013010c0050067c093013500ac017405d002f006404a80948195020003540b10196033000640cf01a4⟩, ⟨0x33cc0f805682180ce041,29,0xed00c8018c0d40184030c03c8012002f0174025c00c810401b803f8085010b02c406580190198025404a40ca810001aa06780d201a7⟩, ⟨0x19e607c02b410c067,10,0xc301a00308023c04a81a9020006600cf01a7⟩, ⟨0x679815a086033810007002d,17,0x3900f800d809c006f024c02000b08196034806a804a0198030a061c0978100⟩, ⟨0xdb3e84b3cc0f907882e016e0b5056828c06802e,15,0x478033811b023805b80b8816f00e2050c039015f00d001a8096813f⟩, ⟨0x33cc0ad043019c08002d,65,0x128023e046c0b90072023a05e00bc80e101c605040a9808b032002a005680ae000a00100aa0000015800cc00480380358066409a807c00e0049800c0017010e06ac0218124024e04ac0b08163032c00c8095012901aa04fc006019e00a006900d3809502bc024009681950354060804a0198030a061c0978100⟩, ⟨0x7c838014602c,5,0x139024c04d402b005d⟩, ⟨0xcf302b410c067,30,0x14807c030601d409c0184026e067c0930186032e018400c81ad035c06a80d380500348067806d8161032c00c80cc012a0252065408000d5⟩, ⟨0xcf309702500f907002e4146067,6,0x280197008204e404381ae⟩, ⟨0xcf303e410c067,28,0x198023404800ba0032021000880e8032e05f40bf8050026a00f009301b0035c036c095012d025206540800161032c066009f01af⟩, ⟨0xcf302e010c067,18,0x478019010c00440cb817d00ac014009a803c024c04000b08196033004f80d781b1⟩, ⟨0x67982500a8051819c07002d,3,0x1400cb8041⟩, ⟨0x679810c06702080b4052019,30,0x5e80160026025c03b002c029604300cf810401b2036c06e0162006406600950129032a035409f01af036206cc04381b202c206580280100⟩, ⟨0x19e612e0380172018,3,0x4600080011⟩, ⟨0xcf302180ce02d,26,0x12008f011a01100da00760084052c0be810c033e06cc030012a02c206580cc01b1010e06d40d9013e035e04a40ca8100⟩, ⟨0x679810c067,18,0xd000f0018406180c1018400b4016c0db01b5036406c409f01af033004a40ca8100⟩, ⟨0x347e0e00518218058019,17,0x1930202043c0d00024010a04d407a8160035c030802b0130025c06180c20183⟩, ⟨0x12e03e01c00c105102180c2058,12,0x228040809a817f01d002300b000cf012e034805c8104⟩, ⟨0x6082a4132086,2,0x8a0102⟩, ⟨0x4a01d00d806483101820a204c82180ce02c,21,0x17701fa041c0a8811502ba01ec0bf8047007604d40dd010d030201700db810900ba062c0c6818c⟩, ⟨0x2a012e04001e40f107503981ca0d806a832415a0a2,6,0x9000e602a205080750152⟩, ⟨0x7c03801820860338184058019,54,0x6980ab0096012806d01bc0150029c02c009d013c040804e0135008402440bf017d021806ec0a70152014a06140b38161030e0628059818801ec03c807a80f301de007c0120021017606e408200d501b806240c301840306017402c81b8030406040db818c⟩, ⟨0xf807003041720860338164058019,54,0x6b00e701d806f0027809e013804d0021008e02fc05f408601bb029c054805280b20040009401100bb01b8016405e00d5018c03200c301840306059c0b4015c030a061c063814a00fe01ec06e80d800ba058406081b8030406040db80f5018006f40c5818c⟩, ⟨0x7c03801820b9043019c058019,22,0x23803b037401f40df007b01ba021c0dc0182030206dc0b081600182036007a80c0037a01740c6818b⟩, ⟨0x3e01c00c1043019c058019,38,0x498069032200e004900370218057400d017d02fe011804f803b026a04080df818501b0061c07a8161018c031c06000c1037a06180c2018300ba01640dc0182030206dc0c6018d⟩, ⟨0x1a9c07002d415008603c81a00ce05901600a4032006,29,0x175020e05000a8814e02a4050805280b2000600800128022004803700c30184030601640dc0182030206dc0ae817f026a017405d818c⟩, ⟨0x1a9c07c038016a0a805202180d006701600a4032006,36,0x2ea041c0988151029c05480848146014a02d000f8021028403240c400f201ea070406e005902ba02ec05c80e901d005fc09a805d030c06100c181b8030406040db818c⟩, ⟨0x2500f807002a010c06803380b0052019,29,0x1b01ea031c0c40187030a07080398001006a001801a0037003c02e407480e802fe011809a81860308060c02e81b8030406040db818b⟩, ⟨0x35ea0f8070028810c019,6,0x1200b901ea03e80638188⟩, ⟨0xf807002a410c07903380b0052019,50,0x72015f024004d80a8814201d402a40538058011200480ae016702c4029405900c60178030006080200044009006a80dc00ba017002c80bb017202700c00053006206180c20183003202500c28187038806e00c10181036e070000a818c⟩, ⟨0x68fc4b80f807903a01b00d506482c015a0a905101e00e0067,14,0x7200f4024004d80a8814201b403cc0c480f2030c06100c180dc⟩, ⟨0x12807c038010c06803380b0052019,51,0x34c055004b01d4071805400a700b0022400900a50168059c0b1001f0042062806480f601e403d407781c50062060002981c30208035406e005d00b8016400a80bb017202700c301840306006404a0185030e07100dc0182030206dc0e0018c⟩, ⟨0x7c038010c06903380b0052019,32,0x16807180108135019205fc07a80ef01d00144027004d01c0017402e0059017602e404e0094030a061c0e201c0030c06100c181b8030406040db818c⟩, ⟨0x6f5b727b0b07c03800b2019,4,0x4803d8065018a⟩, ⟨0x7c038017008603c819c058019,44,0x20e05d80a8816b02ba00f4099817f02a4053801d8042014a02c805e01c700400094011002401b0035402e8059017605840e480b9013802500c28187038807000dc01860308060c0c10181036e04100c6818c⟩, ⟨0xd8589701ca0d806483101700ad05102180f0028,13,0x17601e205ac0a8810602ba04cc0bf803b008404240a9018d⟩, ⟨0x3e01c008603380b0052019,19,0x71c0e40161039202e404e0094030a061c0e201c0037006180c20183030406040db8104⟩, ⟨0x3e01c008603c019c058019,44,0x1dc022009b01cb02a2053805280b4003e008406480f201ea037002c80bb005e05880e48104010602e400a809c012806140c381c4038006180c20183007606e00c10181036e05740bf8042039801740c6818c⟩, ⟨0x1f00e0043019c058019,39,0x1e407580730102044808980c0039400900e6810c02fa00ec02101cc005e058804181c90172027004a0185030e07100e0010401b606180c2018300ba00540dc0182030206dc0c5818d⟩, ⟨0x35e9ac7d0988843f011808003e41d00e507003601700990430180040019,3,0x5680a40014⟩, ⟨0xf907883801b00b805682a41320860338180050019,20,0x39e05f00b60169007c058006380cb0178030406a8015031c06180c20183030406040db8108⟩, ⟨0xd8589701ca0d806a83241700ad05102180f0028,2,0xa701cb⟩, ⟨0x11083e41c80d806b83401700a9051026410c06702080fc07a02c,30,0x3d0144028e05cc099007b01f8015c03f0055027a056c0918122024203fc0b8016d01b8060402e805c00b206dc0818108011402240c5818c⟩, ⟨0x1af4d4e038010c06702c80b0050019,50,0x7c8079003801cc088816903a400bc018016202ae074405b00b401b8005407c018e030c06100c1801e0042008c04b0094020403a00a880a5003e074005d810c02fa04e401d81ce00b206e00c10181036e05740bf804200ba062c0c6018d⟩, ⟨0xd4e038010c06702c80b0050019,30,0x8b003e02bc03500c401d302a2029406a81030210007c0e800bb021805f40ae817f008404e402e803b037006080c081ce00b206dc0c6018d⟩, ⟨0x38010c06702c80b0050019,41,0xfc02d6010001f013302bc055806a010e031002d40c3818503a800840e800bb01aa017002c810302ba05fc0c70139039c06180c20183021004300be804200ba00ec0dc0182030206dc0c6818c⟩, ⟨0xd7a8380102071,2,0x6800c7⟩, ⟨0x1c008603380b0050019,23,0x30004c0096012806140c381d60174075408100e8027205fc01d804201b601740dc0182030206dc0e7018d⟩, ⟨0xdb384001f20f407903c41d80e506803301700a905202640e0029,9,0x14c02e8046808c8179031e03940290158⟩, ⟨0xd6403e41c00c005102180ce06002c00b0052020,50,0x5080a300980294056015102a802c40ec00540266022409a802e02b203140bf80eb017e03a00a10158008a026804c009b009001b804a00db00ba0164081818501f602e405e01860308060c0c10181036e03540b1016301820570060018c⟩, ⟨0x1ac80a403c41a20a204301a00ce058,11,0x28c05280a2015805440aa0183030406040db8185⟩, ⟨0x14809402a00d006702c0140092029,8,0x400cc003803a014002840230135⟩, ⟨0x6b201f20e005102180ce06002c00b0052020,41,0x14802f6053c07e01bb0232042405281db03b40560049010c015e037c0ae809f02fa05fc09a8102029207640b181610178030006080d5030c06100c181820302017402e01b7030a03ec05c818c⟩, ⟨0x35902a107c828810c0670308160058029,41,0x14802f6053c07e01bb0232042405281db03b4043408b809402c60584086005302b0033804b00d1015e037c0bf018002ba03a008200dc030c06100c181820302017402e01b7030a03ec05c818c⟩]
def os : List (Nat × Nat) := [(414,0x19e605682180ce018), (415,0x33cc0a904c82180ce019), (416,0x6c2c1800a304301e40c2019), (417,0x37afa9bcc683c41800b905802a414609804301c8050019), (418,0x37afb0ad4d09604900f907883001720a90518184040008), (419,0x6f5f53598d12c09201e20c005c82a41460860390184040019), (420,0x19e605682180ce028), (421,0x67985400f905682180ce060), (422,0x1b67cc68a842800c005181c8082038), (423,0x19e605682180ce060), (424,0xd4d679815a086040019c08202c), (425,0x33cc0f805682180ce041), (426,0x19e607c02b410c067), (427,0x679815a086033810007002d), (428,0xdb3e84b3cc0f907882e016e0b5056828c06802e), (429,0x33cc0ad043019c08002d), (430,0x7c838014602c), (431,0xcf302b410c067), (432,0xcf309702500f907002e4146067), (433,0xcf303e410c067), (434,0xcf302e010c067), (435,0x67982500a8051819c07002d), (436,0x679810c06702080b4052019), (437,0x19e612e0380172018), (438,0xcf302180ce02d), (439,0x679810c067), (440,0x347e0e00518218058019), (441,0x12e03e01c00c105102180c2058), (442,0x6082a4132086), (443,0x4a01d00d806483101820a204c82180ce02c), (444,0x2a012e04001e40f107503981ca0d806a832415a0a2), (445,0x7c03801820860338184058019), (446,0xf807003041720860338164058019), (447,0x7c03801820b9043019c058019), (448,0x3e01c00c1043019c058019), (449,0x1a9c07002d415008603c81a00ce05901600a4032006), (450,0x1a9c07c038016a0a805202180d006701600a4032006), (451,0x2500f807002a010c06803380b0052019), (452,0x35ea0f8070028810c019), (453,0xf807002a410c07903380b0052019), (454,0x68fc4b80f807903a01b00d506482c015a0a905101e00e0067), (455,0x12807c038010c06803380b0052019), (456,0x7c038010c06903380b0052019), (457,0x6f5b727b0b07c03800b2019), (458,0x7c038017008603c819c058019), (459,0xd8589701ca0d806483101700ad05102180f0028), (460,0x3e01c008603380b0052019), (461,0x3e01c008603c019c058019), (462,0x1f00e0043019c058019), (463,0x35e9ac7d0988843f011808003e41d00e507003601700990430180040019), (464,0xf907883801b00b805682a41320860338180050019), (465,0xd8589701ca0d806a83241700ad05102180f0028), (466,0x11083e41c80d806b83401700a9051026410c06702080fc07a02c), (467,0x1af4d4e038010c06702c80b0050019), (468,0xd4e038010c06702c80b0050019), (469,0x38010c06702c80b0050019), (470,0xd7a8380102071), (471,0x1c008603380b0050019), (472,0xdb384001f20f407903c41d80e506803301700a905202640e0029), (473,0xd6403e41c00c005102180ce06002c00b0052020), (474,0x1ac80a403c41a20a204301a00ce058), (475,0x14809402a00d006702c0140092029), (476,0x6b201f20e005102180ce06002c00b0052020), (477,0x35902a107c828810c0670308160058029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 414 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2f51760ba85c72e29688b105852b915b8ad852b29294609864bf25d92e89584a4251927491245a21a101c7ba3db1ea8f487a23c21e00ea073c38b1bd8db46d43671b20d746a03491a00cf863030d0da05341d40e106b832415c09e04301dc0de05101e00d8062030 else (if page<2 then 0x46da3511988c84632311132890447a22110e886442a1e10ee8234112010fc67d73ea9f48fa27c83e31d54e8673d3981cbce5872038f1c54e247103879c38e1a7093811c04dfc6ee3659b28d7c6bd3561aa8d5269f34b9a58ce065431d9898c3e61b2fa97c8bdc5ec else 0x6b6b5adab0d506983449a22d0c68133f59ccce5671b385982cc065c3275936c4a5f8afb57c6bda5e62ce15b6abd5572aad54aa6f530296d4b0a4c525290146ea28511a8594009fd4e9a7053629b04d426713229884c225e92ca9594a5a50d28493b494240d1de8e9)) else (if page<5 then (if page<4 then 0x81f40be04502180fc07600d0027ff3ff5ff8ff47f8bfbdfc6fe27efbf69fb0fd17debef1f44f967c83e01ebcf517a73d29e36ec075f3ac5d4aea174f3a61d28e937493a35cd4e6672f3849bf6dfa6fbb7d9be8dee6efb771bb6dda6ecb75db8edbf6df36f5ae2d70 else 0xa0cd06282740b9fccfe27e13e89f0cf6a7ad3a59cace5270d3799bc4dda6e53719b84dba6db3699b0cd826bb35c9abcd5a6a334d98b4c4a5ef2f59724b725b32d09674b325932bb95ccae256d2aa954ca9e545294906c6563031768b1453229705e82dc12e095044) else (if page<6 then 0xbe55f16f897bdbde5ea6f517a7baddd6aeaf74bb9adcc6e5d726b905c72e35712b88dc3ee1d6eab6b5af6d2368bb3f59aec57618afad7c6be15e8af0d6f6b795b6ad955f2aed55aa9dd4dea5b50ea84d3e29e94f0a6852ae9554a0a4151be8c1454a1a50c685d422 else 0x3661b2fd976cb7633b08d71eb7b573a6ad2de9074419d1c5de22306f836c1adfb2fcf7e4bf0df82fbf7debed5f62fad7cc))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6125 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6125 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6125 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6125 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6125 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 11, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 395) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg395 : ∀ k : Fin 3, 6172 ≤ seedRef (395+k.val) ∧ seedRef (395+k.val) < 6226 ∧ seedMask (395+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (395+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 395 ≤ i) (hi : i < 398) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg395 ⟨i-395,by omega⟩
  rw [show 395+(i-395)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg398 : ∀ k : Fin 1, 6226 ≤ seedRef (398+k.val) ∧ seedRef (398+k.val) < 6310 ∧ seedMask (398+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (398+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 398 ≤ i) (hi : i < 399) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg398 ⟨i-398,by omega⟩
  rw [show 398+(i-398)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg399 : ∀ k : Fin 1, 6310 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 6378 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (399+k.val)-6310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 400) : 6310 ≤ seedRef (i) ∧ seedRef (i) < 6378 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6310) := by
  have h := origin4Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6310 ≤ i) (hi : i < 6378) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6310) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6310+(i-6310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg400 : ∀ k : Fin 1, 6560 ≤ seedRef (400+k.val) ∧ seedRef (400+k.val) < 6619 ∧ seedMask (400+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (400+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 400 ≤ i) (hi : i < 401) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg400 ⟨i-400,by omega⟩
  rw [show 400+(i-400)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg401 : ∀ k : Fin 2, 6673 ≤ seedRef (401+k.val) ∧ seedRef (401+k.val) < 6732 ∧ seedMask (401+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (401+k.val)-6673) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 401 ≤ i) (hi : i < 403) : 6673 ≤ seedRef (i) ∧ seedRef (i) < 6732 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6673) := by
  have h := origin10Pg401 ⟨i-401,by omega⟩
  rw [show 401+(i-401)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6673 ≤ i) (hi : i < 6732) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6673) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 6673+(i-6673)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6673) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg403 : ∀ k : Fin 2, 6732 ≤ seedRef (403+k.val) ∧ seedRef (403+k.val) < 6789 ∧ seedMask (403+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (403+k.val)-6732) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 403 ≤ i) (hi : i < 405) : 6732 ≤ seedRef (i) ∧ seedRef (i) < 6789 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6732) := by
  have h := origin11Pg403 ⟨i-403,by omega⟩
  rw [show 403+(i-403)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6732 ≤ i) (hi : i < 6789) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-6732) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6732+(i-6732)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-6732) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg405 : ∀ k : Fin 1, 6789 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 6849 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (405+k.val)-6789) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 406) : 6789 ≤ seedRef (i) ∧ seedRef (i) < 6849 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6789) := by
  have h := origin12Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6789 ≤ i) (hi : i < 6849) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-6789) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6789+(i-6789)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-6789) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg406 : ∀ k : Fin 2, 6849 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 6901 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (406+k.val)-6849) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 408) : 6849 ≤ seedRef (i) ∧ seedRef (i) < 6901 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-6849) := by
  have h := origin13Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6849 ≤ i) (hi : i < 6901) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh13) (i-6849) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 6849+(i-6849)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt13 (i-6849) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg408 : ∀ k : Fin 6, 6901 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 6961 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (408+k.val)-6901) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 414) : 6901 ≤ seedRef (i) ∧ seedRef (i) < 6961 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-6901) := by
  have h := origin14Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6901 ≤ i) (hi : i < 6961) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh14) (i-6901) := by
  simpa only [show 6901+(i-6901)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt14 (i-6901) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6961, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs401 : i < 401
  · by_cases hs398 : i < 398
    · by_cases hs395 : i < 395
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
    · by_cases hs399 : i < 399
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs400 : i < 400
        · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin4Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin8Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs405 : i < 405
    · by_cases hs403 : i < 403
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
    · by_cases hs406 : i < 406
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs408 : i < 408
        · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin13Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin14Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 64 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<64) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<64) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State15]
  by_cases h : i<6961
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6961 < 64 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6961) hj
    change Sat f (wantedMask (i-6961))
    rw [q]
    exact outGood f good _ hj
