import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x1b94d37036807402200e002800c004, 0x10e004, 0x36c144004, 0xdeb89200ca05500a0030010005, 0x6f5c08802d0148050010005, 0x6f5c0aa04901a80b4010005, 0x6f5c0ce05502480d4018005, 0x2a806402a005, 0x2a807402a005, 0x2a80d402a005, 0x46005, 0x32815408a005, 0x29006802c0134092005, 0x1b0a06d0330098005, 0x37240f005101c00ca005, 0xa4019c0b60580280124052007, 0x2b812408e007, 0xcc7046013006102c015c0aa03800c8048014008, 0x1bd7d9b028413204f0180038018008, 0x9402a00f206801a80b4052008, 0x54028c0d005b01c00c005a008, 0x5200d0058028012408c008, 0x198e0248048014009, 0x16c052009, 0xa2009, 0x5802300e004c01840bc05c02c00e006e035011006402400a, 0xb600b, 0x53019806502d814009a00c, 0x4200d, 0xa200d, 0x6f5c0bc03e010007c02c00e, 0xd0a679c25c0ae03700f804c00e, 0xa703380bc050027812808c00e, 0xa703380dc05e028013c09400e, 0x4200f, 0x13c05e00f, 0xa200f, 0x11e00f, 0xb6013, 0x9a02d007803801a80c8048014, 0x12a015, 0x1f80dc066017, 0x12e017, 0x4c02180b6018, 0xcc02e014009904b0250110018, 0x337426412e0284132018, 0x492018, 0x2c00e0030816c092019, 0xcdd021803c01c, 0x19ba050826403c01c, 0x337998d04f027003c01c, 0xcdd036c03c01c, 0xcde663c03c01c, 0xb601d, 0x2080fc06e01f, 0x30817c0ae01f, 0xb601f, 0x9f84b02480f805001e20ec074033c1800700260104052020, 0x50018004101f00f0070020, 0xb003800c205e02e01600a0020, 0x5801c0079030816c0a0020, 0x62021, 0x184082021, 0xa2021, 0x142021, 0x33d19b915006a01d00e50530220050022, 0x33d19b90540288050022, 0x37259bb075036c074022, 0xcf466ec144022, 0x146023, 0x1b6023, 0x3380bc052027, 0x2a00b6028, 0xcf403f81f80e806d03041600a90518264110028, 0xd403a01600a90530290110028, 0xd403c41ca0a90530290110028, 0xd403a01700b00548290110028, 0x19e8cdd86a01e20c90580298148028, 0x4b2028, 0x1c80dc06a029, 0x1b93cde03841b20c9043016c072029, 0x6d8194092029, 0x34819c092029, 0x36cc0a303501a4092029, 0x6d981d40a303c81a80d2029, 0x960152029, 0xd0a679c15802c, 0x4ba02c, 0xd6405301e20ed05681840b602d, 0xcc05181c40b602d, 0x2b80b602e, 0x6b81dc0af055029811c02e, 0xd0a679c15c02e, 0x37819c09e02f, 0xa2031, 0xd20684c4900e006082f4080034, 0x2d00b6034, 0xd20684c168034, 0x4ca034, 0xd20684c16c036, 0x1a14cf386b81540a6047010407e037, 0x172039, 0x34dda3f0e0040017c0ba05c028008003a, 0x34dda3f06002e808003a, 0x6d830008003a, 0x1b0a067016809c03a, 0xd8507381b60d0063023809c03a, 0xd3704a410c07e03e01c80d403a, 0xd3668fc17403a, 0xd37690417403a, 0xb603b, 0x17e03f, 0x1c008003fc1700ad05182800b6040, 0x4001d80da06082f01740b8056828c118040, 0x7002000c105e02e0140040, 0x4081e40c2041, 0xaa01e40e806102e01540a4044, 0x18a045, 0xd7a05581ac079033816c0b0046, 0x6b2353614e06701b80b6046, 0x18e047, 0x1a9cd368320184048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x36c0d0049, 0x192049, 0xb604b, 0x3595a9b067033009c04c, 0xf9078836c19a0b505682a411004c, 0xe603941b80d0066832811804c, 0xe603c41b80d0066832815a04c, 0x7301e20db068033415a04c, 0x7301e20e506d833419204c, 0xd646a6c19804c, 0xd656a7419804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x1d00de06c034019e0ca064828810e04e, 0x1dc0e806f03601a00cf064828810e04e, 0xe703b81a00cf065031811c04e, 0xe703b81bc0d0067831811c04e, 0x10e83b81b60d0067830814404e, 0x6b2043a0db068031814404e, 0xd646a6c19c04e, 0xd656a7419c04e, 0x4fe04e, 0x1840a204f, 0x1c40a204f, 0x1c40c2051, 0x6b2b4da0ce06403080c2051, 0x1a2051, 0xb6053, 0xd7a6b1c1a8054, 0x3c81d40ca055, 0xd7b6b241ac056, 0xd7a6b741ac056, 0x5801c008003081780b8058, 0x1b2059, 0xdc96b741b405a, 0xba05b, 0xbe05b, 0x6e4f37998d0f004001c20d806803340c005b, 0xdc903800c005b, 0x5801b20c904c82000c205b, 0xd605b, 0x1b930f804001e20e806783340e005b, 0x36c60f805d81e00e405b, 0xe605b, 0xdeb03e00f005b, 0xfa05b, 0xfe05b, 0x28810c05b, 0x28c11205b, 0x1a9cd0b07c41e40ea07403981b00d0066832414405b, 0x37afa6e072832414a05b, 0x1b605b, 0x1b9308083c41c205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x37240ea07001c80d4060, 0x6d981d40e607203800d4060, 0xd916c2c3c00db06c0340132060, 0x1e008003fc1c20d8068033c140060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x7801f20e106d8340140060, 0xdb36bd41c0060, 0x6cd81c0060, 0x4081e40e2061, 0x9601c2061, 0x1b9203901a80cc064, 0x36cc0ea05181a80cc064, 0xf806d81e00cc064, 0x37240f007501c00ce064, 0x1b9207801c00d6064, 0x1b92078036c0e0064, 0xd7a83901b6064, 0xd9c6c2c1c8064, 0xce065, 0xd6065, 0xdc96c2c0e4065, 0xe6065, 0x1ca065, 0x36cdb3707503980d4066, 0x1b6407503980d4066, 0x37240f207303900d6066, 0x37ac0fe07e03c00e0066, 0xd6067, 0x6e535ba0f007203680e0067, 0xe6067, 0x1ce067, 0x7882040e2069, 0x1d2069, 0x1b9205881c80e006a, 0x1b9207801c80e006a, 0x6e400e406a, 0x1b6407503981c806a, 0xdb26cdc1d406a, 0xdb36ce41d406a, 0x36c406a, 0xe606b, 0x1bd6dc883f81f806b, 0xdc983f81f806b, 0x7c02000f1074034010206f, 0x1de06f, 0x3c210007903c41d40e807303601a00c90580288110070, 0x8c01e40f107703a81d00e106d02e8160070, 0xf803c41dc0ec0740340160070, 0xf803fc1e20ec0740340160070, 0xf804001e20ec0740340160070, 0xf803f41e20ee0740340160070, 0x7c02000f10770334192070, 0x7c02000f107703941a0070, 0x7c02000f107703a01a0070, 0xdb283c01b6070, 0x542070, 0xa801e2071, 0xdc96bd41b4072, 0xdc96d941e4072, 0x1b9307c01f80f8078, 0x3781b9107e03e00f8078, 0x36ca0fe07e03e01e4078, 0x37adb9107f03f01f0078, 0x1b9307f03f01f0078, 0x6d9c1f0078, 0xde06e4c1f807c, 0xfe07d, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x202081, 0x66e81b6086, 0xe403e41ce0d80680324110087, 0x264112087, 0x116087, 0x33c11e087, 0x126087, 0x5b826412e087, 0x31c12e087, 0x146087, 0x31c14e087, 0x11603d81dc0e80738318152087, 0x7201d00cd0648318188087, 0x67832418e087, 0x73832418e087, 0x73833c18e087, 0x3900f10738360192087, 0x13f07381e20e7068033c194087, 0x8701a00b00500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x11883d81d00e506d82e016e0b0054829812c088, 0xd403a01700b00548298148088, 0xf407603a01ca0d80668324148088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x22207403901a80d0066032418c088, 0x7201d00d8068032418c088, 0xe403a01ca0d80680334192088, 0x324132089, 0x4440e806c03401920c6061028812408a, 0xd603b01780b005682a814808c, 0x14208d, 0x33415a08d, 0x16208d, 0x66832c18a08d, 0x76833418a08d, 0x1a208d, 0xdb02f81700b7059029813e099, 0x4900e50548294142099, 0x304142099, 0x384142099, 0x39a0f1074036c1b00d00668324144099, 0x5c82d4152099, 0x6082e4152099, 0x7c82e4152099, 0x7c8364172099, 0x708364192099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x7801f20f1070836c1b0099, 0x7c83841b2099, 0x6082f415a09d, 0x7f830417e09f, 0x9241b20a1, 0x13f08741b60d006783181840a2, 0x8741e40ea07303901840a2, 0x8a41e40ea07303901840a2, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6b741760a3, 0xdeb6b741b40a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x150039416a0a5, 0x39418a0a5, 0x3b41ca0a5, 0x4b20a8, 0x6082e416a0a9, 0x6082e416e0a9, 0x1aa07502e815c0ab, 0x4ba0ac, 0x6082f416a0ad, 0x7e830417a0ad, 0x76839419a0ad, 0x7883b419a0ad, 0x9f839c0f106d834019e0af, 0x7f83c41de0af, 0x15007c02000f107703a01c20b0, 0x1820b1, 0xa801e20b1, 0x8841fc0fc07903a81b40ba, 0x8a01fc0fc07903a81b40ba, 0x1b60bb, 0x8002020fe07e03e01c00c0, 0x8083e41e20c1, 0x3980ec06d834019a0c4, 0x6a83341920c5, 0x7283341920c5, 0x6b833c1920c7, 0x7083641aa0c9, 0x7083641ae0c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x7883a41ce0c9, 0x7c83a41ce0c9, 0x7c83c41d20c9, 0x1ca07503681980cb, 0x1b60cb, 0x3c41a20cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0x7e83c41da0cd, 0x7883bc1ce0cf, 0x8083e41ee0d9, 0x1ba0db, 0x1be0db, 0x1d60db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x33700db, 0x33cc0db, 0x34de0db, 0x35340db, 0x6e4b6160db, 0x6f5b6ca0db, 0x36ce0db, 0x6f5b7200db, 0x372a0db, 0x3fc1de0df, 0x4041fe0df, 0x8083f41e20e1, 0x8083fc1e20e1, 0x7e83c41da0e5, 0x1d60e7, 0x7f83c41de0e7, 0x1e60e7, 0x36cdb0b07c83c41d40e9, 0x36cdb0b12e03e41d40e9, 0x1fa0eb, 0x1fe0eb, 0x5420f0, 0x1fa0f3, 0x1fe0f3, 0x4041fa0f5, 0x37ae119, 0x37ae12f, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae161, 0x450199, 0x462199, 0x4401a9, 0x4441a9, 0x4521a9, 0x4621a9, 0x43a1ab, 0x4421ad, 0x43a1af, 0x4621af, 0x43a1b7, 0x4381c1, 0x4461c1, 0x4501c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4461cb, 0x4381cd, 0x4421cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4461cf, 0x45a1cf, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x4601e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x438201, 0x9704b0248, 0xa804b8258, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x36cda6f, 0x3729a6f, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x35edacb, 0x6f5b5ebadd, 0x6e53647add, 0x3615af5, 0x3645af7, 0x366db0b, 0x36c9b0b, 0x36c9b39, 0x37adbc1, 0xf003e41c80db06c03241840a204c81c40a203a, 0xd8508741b60d0064828809c03a, 0x6b23537a6d0660320184051, 0xf8072036c0f0064, 0x36c1aa0c204c81e00a203a, 0xd6407841d00e506d83601920c2051022010e051, 0x1a6dcf4036c1a80c204c81e00a8051, 0x7c836c18409902a814409203a, 0x7c836c1840a304c81e00a203a, 0xf083e41e20db06c03241840a204c821c0e0051, 0x36cba6d0f083e41e20db06c030814409904381c00a2048, 0xa804520f907883a01b60d006783341840a204c821c09c04c, 0x1b93db283e41e20db06c032018409903c01c00a203a, 0x690342619807c8360140099044015402a005, 0x1bd7d9c03e41e20e006d836019a0c9061028813207002a814409803a, 0xe8070036c1b00c9051014409a03a]
def ts : List Step := [⟨0xdc9ed941f20f106d836018409903c01c00a203a,45,0x810118025406001cd010e07940f3016503c604c80f0809902de059c0e701d203a007300e5017702f807780ee81db00d807100e10175020001100ef81c3038a01b40bb0158008c05e407000e402e605c80bd0170⟩, ⟨0xdeb87003300f9078836c1700a004c825010e05e02880e803e018,19,0x5680330067006c01bc031801e020c00a80160024007e01b40bb0158038807080ba8102⟩, ⟨0x6f5c38019807c83c41d00db06783341700a204c81c00c205702a8144074015,43,0xe40dd8042029006b4041015001080530034002d024e07a001b802e00c20188019800700120020014003f013205b80b38174038405d40010102020001100e181c500da05d80ac00460320022804a0095⟩, ⟨0xdebebd44fc0f1074036c1b20cf06683081700a205082640e00550288130074014,40,0x24c04540a40039008204240dd819c026e06b40d701ab010605a8065000300d004d8093811f003a006001f809902dc059c0ba00020204040002201c3038a01b40bb0158008c05540788190⟩, ⟨0x1b37d20073425c0f907883a01b60d906783341840b80510280110070035014409c041,52,0xc60450032016d0290007c07581bf008e01040b5014c02960170068813802400398084810702a204400dd81130338024009b819f033a06bc0d681ae0356009004c815802ce05c40b8017402f407080ba815501e2025008201000088070c0e28046⟩, ⟨0x1bd7d7ae8505401cc078836c19a0550288130028005,14,0xb500ca02b6002c03a8004009c06fc02b014c010a006004c8175⟩, ⟨0x6e4f6ca0f9078836c18409903c01c00a203a,72,0x2d403ac09c015a0220019c0dd81af03d606b40d581ec03d407a40d2019703c402500440098012a02280c281d30180074404e81cd039601e40968133026204bc0f380e4013205cc0b3817202e205c00bd01ce03a407400e601ca02ee05f00ef01dd03b601b00e201c202ea000808101000088077c0e181c500da05d80ac004602aa03c40c70179⟩, ⟨0x36ca0f9078836c18409903c01c00a203a,37,0x8703ca079809901e002ca04bc03c81cb01c0073407101d101e805e00f6817902e205c00bd017703bc07740ed806c038807080ba81000088077c0e181c500da05d80ac0046⟩, ⟨0xf9078836c18409903c01c00a203a,47,0x25404881a50182043408780df01bc038c0bd808603ca04a404381e6026407800b2812f00f2072c0e681d103a807540f7009902e605c80b8017703bc07740ed806c038807080ba81000088077c0e181c500da05d80ac0046⟩, ⟨0xdeb03c01b6070,10,0x7e00fb01fa031c06600d403ac05cc0b90170⟩, ⟨0xdebecd83c00f906d82640a204f,9,0xbf0182004804a805e0048007400c0099⟩, ⟨0xdebecdb5900f9072836c1920c2051026410e051,11,0x24804601f103b8058804c816f02ce05dc081012f⟩, ⟨0x6f5f6c80f906d83241840a204c821c0d4051,17,0x1f1036802440d381a5021a040406f01f201be02640b80102039a07440ea012f⟩, ⟨0x7c836c18409903c01c00a203a,30,0x6400e4019a07cc0f80079039607340e881d401e007bc0b9817203bc07740ed806c038807080ba81000088077c0e181c500da05d80ac0046⟩, ⟨0x6f5f6c80f906d8308144099028813809003a,33,0xd302c4059007200d5011807cc09780790396073403481d103a802640b9816f0164059c0b9017100d807100e10175020001100e181c500da05d80ac0046⟩, ⟨0x6d941b606b,6,0x7a00e401c405cc0b90171⟩, ⟨0x36140f906d83241840a204c81c40a203a,20,0x3ae05880d9008c03b001a404c816f0164059c080004403860714036817602b0011804b012f⟩, ⟨0xf906d83241840a204c81c40a203a,35,0x204046011b02c404e408081a8036a02e80fb812f013205bc0b3817102e007380e901d0039807280bb817c0204040002201c3038a01b40bb0158008c025804b808b⟩, ⟨0x6f5f6162a00e606a01f20db066830814c0a204c81900a204e0260120074014,36,0x2b6051c03a8115025800100a4004e030c06fc02b014c0240048404180cb01c007d80fa8018013205b80b3817002f405d40010102020001100e181c500da05d80ac0046⟩, ⟨0x3e41b60c204c81e00a203a,75,0x12c0210004028c01d40ad816a00ac062409001f90106034009c810e039e07900848198026e066c0d601b6036406d40d980ba025004cc06001d1039a022004981cb00f207e004a008b012e02580fa01020200000802201df03bc006004c816e02ce05c40b8017402f401180e701d203a007300e5017702f807740ed806c038807080ba81c3038a01b40bb0158⟩, ⟨0x7c036c0f006b,3,0x31806680d5⟩, ⟨0x37240db06102640e4071035014409c03a,23,0x6c805e01d8025004b803c80b800fa025c04c816f02dc05c003601c4038405d40ac0144039607340e88178⟩, ⟨0x3c41ca0de06c034019e0ca064828810e04e,2,0x460161⟩, ⟨0x6f5f725a6dd200a801e20e506d836019e0c2058026410e06a03381540a204e,37,0x19b036a013005e014502540108094006100a4036805c000600fc01f003c81fd003a02640b7816e02ce05c00ba0046038405d40e181c50004051008101cb039a07440bc00d7⟩, ⟨0x1bd7d6469b74802a007883941b60c2058028813208803381540a2049,30,0xd600840332053002601bf028a04a8021004e00c2014806d01d9000c01f803d007f003a02640b7016702e805dc02301c202ea070c0e28002⟩, ⟨0x6d8308132078032014409c03a,55,0x21c045015d0182045c0d2812e02c204300ec007903fe07f806480db01e207f007c00dd01ae0768063009902ee07740ed806c038807080ba81c3038a01b40bb0158028804080800043008c072c0e681d101be07ec07b817102e001a40bc00f903f405cc0b900b2⟩, ⟨0x44421c07f03f01f00f1077039c1c80d4068032418c0b004c823810e070,15,0x444093812302b204b808c80e901de045c0878163020406940db81bd⟩, ⟨0x36c18409903c014409c03a,52,0x37e0530027008500a201e80ec8079040206c00d5816c00d4024400700db01e204380fe00d2019e03400660200020801a404c80b202ee01b00e201c202ea05600ed80f702e200080a20100008605c002301cb039a07440bc00f902e605c80fd81fa⟩, ⟨0x6e4b6c81c8075036019208703801a80ca005,5,0x10f01a400380660144⟩, ⟨0x1b60c204c81e00a203a,46,0x4300c903b4080c0d401ac036a06cc05e0128025c030403c8087012a01ec04480960404037c0fd81cb039a04000e88002008605e00a200f701f207e803601c4038401180ba817702e005c40b9016e02b005bc0b98099⟩, ⟨0x6cdb591a9b07e83c41d00e606482c01440a004c81c00a204f,13,0xbd01ce04b80b4817f0182021c04a8089013204700c3818a⟩, ⟨0x37240fd07283681b00c906303081480a204401c00b6051,23,0x340450116014a06300bf80eb0372047404c80db0206041400080ae03a803d00c5018102c2037005500a7⟩, ⟨0x37afb92d4de9b81fa0e606d03241840a205002640e0051,39,0x6a408581bb02ba03ac04380ff0114027c052812e014008180860092040a02c40b0818101bc037c07a018a030e026408e00a3014402b806d80dc014e06580e680f3015402840e601ca⟩, ⟨0x6b235360ff07883941920b004381c00c2051,13,0x1b9034e03a8085810c02d405740490087012a022804c8161⟩, ⟨0x1b92d4d83e01cc0da06483081440a004c81e00e0051,43,0x2c004380ee011205f404900be0176039c0c0012e018208200b080de01be03d00c4018b01fc03d81038099038c071c0e400fa023802b005680ae0156037406d80dc014e072c0e680f3015402840e601ca⟩, ⟨0xf803fc1e20e70708334192070,3,0x3b40c00183⟩, ⟨0x11407c01e20e707083681a00cd06482e8160070,8,0x1d605ac0bf8157041406080c20163⟩, ⟨0xd856b235360f107383841b40c906102e81600a204c821c0e0051,21,0x11001240250044800d02cc082c0dc81aa036006a008e810f025c02640818105000206080868163⟩, ⟨0x1f007c03c41dc0e8068033c19a0c9058028813207803801840b604e,16,0x11a05f805300fe01fe03d807680ec015802b405700dd0154029c0cb00ab⟩, ⟨0x6e4b5360f8064830814409903c01c00a203a,50,0x910117022004480d481af037606dc106816c0208024804a0087012a0228052820c019c03100b1810d01b00824018804403860714036800a0152073400080e101b8036c07980ae014e02a801c00350142026410201c801f404700e601ca⟩, ⟨0xdc983e00f005b,3,0x3d405680ac⟩, ⟨0x22d0e703b81a00cf066831818a0b0050023811004e,3,0x488089008e⟩, ⟨0x3d81dc0e807383781a00cf06302a410e04e,4,0x362023c0850104⟩, ⟨0xdc983e01b6078,3,0x3e40b90173⟩, ⟨0xdeb830016804101e00e006e035012008002e014,5,0x29004e00e80c78190⟩, ⟨0x6e501da0cd05681c00ce05b,7,0x3580a78150016407300e500b5⟩, ⟨0xdc9e6f331a1e007883a81cc0e406c03340c005b,6,0x5200b30172029c05b0168⟩, ⟨0xe403c41d00d8066832414607903801840b6058,50,0x7401a00078016c02d0022004a01740730020012a01dc049015e00ec031404e00740136057003a80780230046805180a20134020005380b6027604f00a00141015e04f80e68143032606500ca8196027e02c80e601ca016a05a00aa80f1⟩, ⟨0x1b93d6407c02c014e07883a01c00cd03801840b6058,14,0x1100210076025404900a801ca03fc04f80a30144020005a8168⟩, ⟨0xdc9eb234281c90b005381e40f107503a019a0ba03801840b6058,25,0x2300b800840a9009502ac0248073016b0150054c07580b3042e06e40d381a60146020005900b5016805a00aa80f1⟩, ⟨0x6e4f5e99bc08c03841b20c904301840b6058,19,0x44028001701360278015804e02be058009700c3004c00680e601ca016a00d001c0035⟩, ⟨0x1a400d405802300e807003041600a90530290110086030816c0b0022,15,0x640300063005605240a5012b00ca04540518026003402880e100b4⟩, ⟨0x69b81e20e8066832414607903801840b6058,67,0x534030011e0240004c02c014c00ae06fc0a4021a00a8005c026819c033c019c0de01b800e6085c04f8219042c028c05100b60388070805a0045027404ec09e00af006000e001a806b021002b005500a7015a06340c9015501e207040e18218038a01b40370196032604fc05901cd028604f80e601ca016a05100a08140⟩, ⟨0x2000f107603a01b40c105e02e81700ad05182800e0040,7,0x6e807581a4024801c80388154⟩, ⟨0x24808003c41d80e807002b41500a305002640e005b024810006002d,48,0x34206880928070026a018c07f0032009e03ec09a005f029c0870032801400a6012005600ad014e02c805b013b027a05080a200160034009801a01c1038607140368038006a019c0e480b7027c07300e500b500dc07100e100b4⟩, ⟨0x96049010007883b01d00e0051828013207002d8124080030,32,0x9201c00a701a304380668095804a00aa0874059013a027602bc0e181c500da055003381c9016e04f80e601ca016a01b80e201c20168015c0a601be⟩, ⟨0x4b00f107403801b20a3030816c0b0049,66,0x10000a017c04f009b00e204c409681300240005407a805901b2030810f00580298015c0df00ac015a01140a201cd028606440c900160034009801a01c1038607140368038006a03fc04f802e005600bc084003d0080019c01f003b00f802880518196027e02c80e480b7027c07300e500b500dc07100e100b4⟩, ⟨0x25907883a01c00a3030816c0b0049,54,0x78000018a003000d8087042e06e40cd021a00a603c80a4004e038000d400d00a7016c0420022813a027605000a200af039a050c0c681910324064c036801c02a8019c01f003b00f802880518196027e02c80e480b7027c07300e500b500dc07100e100b4⟩]
def os : List (Nat × Nat) := [(487,0xdc9ed941f20f106d836018409903c01c00a203a), (488,0xdeb87003300f9078836c1700a004c825010e05e02880e803e018), (489,0x6f5c38019807c83c41d00db06783341700a204c81c00c205702a8144074015), (490,0xdebebd44fc0f1074036c1b20cf06683081700a205082640e00550288130074014), (491,0x1b37d20073425c0f907883a01b60d906783341840b80510280110070035014409c041), (492,0x1bd7d7ae8505401cc078836c19a0550288130028005), (493,0x6e4f6ca0f9078836c18409903c01c00a203a), (494,0x36ca0f9078836c18409903c01c00a203a), (495,0xf9078836c18409903c01c00a203a), (496,0xdeb03c01b6070), (497,0xdebecd83c00f906d82640a204f), (498,0xdebecdb5900f9072836c1920c2051026410e051), (499,0x6f5f6c80f906d83241840a204c821c0d4051), (500,0x7c836c18409903c01c00a203a), (501,0x6f5f6c80f906d8308144099028813809003a), (502,0x6d941b606b), (503,0x36140f906d83241840a204c81c40a203a), (504,0xf906d83241840a204c81c40a203a), (505,0x6f5f6162a00e606a01f20db066830814c0a204c81900a204e0260120074014), (506,0x3e41b60c204c81e00a203a), (507,0x7c036c0f006b), (508,0x37240db06102640e4071035014409c03a), (509,0x3c41ca0de06c034019e0ca064828810e04e), (510,0x6f5f725a6dd200a801e20e506d836019e0c2058026410e06a03381540a204e), (511,0x1bd7d6469b74802a007883941b60c2058028813208803381540a2049), (512,0x6d8308132078032014409c03a), (513,0x44421c07f03f01f00f1077039c1c80d4068032418c0b004c823810e070), (514,0x36c18409903c014409c03a), (515,0x6e4b6c81c8075036019208703801a80ca005), (516,0x1b60c204c81e00a203a), (517,0x6cdb591a9b07e83c41d00e606482c01440a004c81c00a204f), (518,0x37240fd07283681b00c906303081480a204401c00b6051), (519,0x37afb92d4de9b81fa0e606d03241840a205002640e0051), (520,0x6b235360ff07883941920b004381c00c2051), (521,0x1b92d4d83e01cc0da06483081440a004c81e00e0051), (522,0xf803fc1e20e70708334192070), (523,0x11407c01e20e707083681a00cd06482e8160070), (524,0xd856b235360f107383841b40c906102e81600a204c821c0e0051), (525,0x1f007c03c41dc0e8068033c19a0c9058028813207803801840b604e), (526,0x6e4b5360f8064830814409903c01c00a203a), (527,0xdc983e00f005b), (528,0x22d0e703b81a00cf066831818a0b0050023811004e), (529,0x3d81dc0e807383781a00cf06302a410e04e), (530,0xdc983e01b6078), (531,0xdeb830016804101e00e006e035012008002e014), (532,0x6e501da0cd05681c00ce05b), (533,0xdc9e6f331a1e007883a81cc0e406c03340c005b), (534,0xe403c41d00d8066832414607903801840b6058), (535,0x1b93d6407c02c014e07883a01c00cd03801840b6058), (536,0xdc9eb234281c90b005381e40f107503a019a0ba03801840b6058), (537,0x6e4f5e99bc08c03841b20c904301840b6058), (538,0x1a400d405802300e807003041600a90530290110086030816c0b0022), (539,0x69b81e20e8066832414607903801840b6058), (540,0x2000f107603a01b40c105e02e81700ad05182800e0040), (541,0x24808003c41d80e807002b41500a305002640e005b024810006002d), (542,0x96049010007883b01d00e0051828013207002d8124080030), (543,0x4b00f107403801b20a3030816c0b0049), (544,0x25907883a01c00a3030816c0b0049)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 487 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x2af154ca9053929a9474a124fa27c13b099849f24f126893249723510a884c4071f10efc75e3871a28cd864c3201870c045e22ec1720b605a02be15a89e84b225212288d445621910a075438c1ba0d7050426812a090834c13809804982040c405102480f0074009 else 0x53d29d14b8a5b52ca9614a8a43512a8894389f84e426b533e98d4c5a4411f68fa47ba37d1ba8d646a234d19a88f44321650ac82c413a014f987bd3d89e6ceea77339e1cd8e026ec36b1b50da66bb3561a50d1267833b19d0ce266531216f0b745ab2c915e4af056c) else (if page<3 then 0x65632ad952ca7653325d90ac83630b17d8b4c59629b149894c49621b105880c3f61f30f1876c37619b09d848c2260d306582cbee5ec2f29792bbb5d82e8572cb825bf2d29690b455a1ad09676b3a59baccd636b19574aba15caae15702b755a6ad155faad152aa8b else 0x70d3851c26e0f706b815c06e02700b7d9beadda6ebb755b80db96dc36cdb5cd9c6cdb669b32d956c135edaf4d676b33585ab6d5a6acb55daa6d526a8b541a98d3b69c34d9a5cd24691b489a40d1c68c345da22d0d683b415a04cff67e33c19c6ce266eb30197ecbd)) else (if page<6 then (if page<5 then 0x852428a14109e84ec27212b09284842220d304781940c606102e814c0a2041012808403a015006802c00e004f367993cc1e5ef2d792bc51e00ee576bbb59da4ed17683af9d78eb57533a95d42e9d74e3a5dd2ae93748ba31d12e8273cb9cdcdee6e730b96dcb2e49 else 0x97dcbe25ed2f19784bbe5dd2ed975cbaa5d32e89734b965c92e3970cb825b72a394c4a5a52b2919444a0a50127f93f49f64f9276939c93a45f22e91247e63df1c78e147022d916a8b3c58e2bb14a8a4c51227f13b899445a21b10686cc35e1ad0b085742ae1530a8) else (if page<7 then 0xa8b543ea134f6a7ad3d29e74f2a78d37a9b94dba6d53669674b1a57d2ba95b4aaa54d2969434a0a4fd27a93b48ea46d22e8e9467a3151768ad455a29d14a8a3443a20cff67c93dd9e84f267793a99c4cdf26ab33e99dccea665328993cc6a63331798acc526192fc else 0x5b42d9f6cdb665b1ed8d6c3b615aced496a1b4fda4ed1567bb3bd586ab955aaacd562aab554aa9d54aaa3550aa7d53aa97549aa3550aa83540a9fd4faa79519))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5474 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5474 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg448 : ∀ k : Fin 23, 0 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 5474 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (448+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 471) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
  by_cases hh256 : i<256
  · by_cases hh128 : i<128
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
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hh384 : i<384
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hh448 : i<448
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · have h := origin0Pg448 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg471 : ∀ k : Fin 4, 5720 ≤ seedRef (471+k.val) ∧ seedRef (471+k.val) < 5788 ∧ seedMask (471+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (471+k.val)-5720) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 471 ≤ i) (hi : i < 475) : 5720 ≤ seedRef (i) ∧ seedRef (i) < 5788 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5720) := by
  have h := origin6Pg471 ⟨i-471,by omega⟩
  rw [show 471+(i-471)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5720 ≤ i) (hi : i < 5788) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-5720) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5720+(i-5720)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-5720) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg475 : ∀ k : Fin 12, 5788 ≤ seedRef (475+k.val) ∧ seedRef (475+k.val) < 5841 ∧ seedMask (475+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (475+k.val)-5788) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 475 ≤ i) (hi : i < 487) : 5788 ≤ seedRef (i) ∧ seedRef (i) < 5841 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-5788) := by
  have h := origin7Pg475 ⟨i-475,by omega⟩
  rw [show 475+(i-475)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5788 ≤ i) (hi : i < 5841) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-5788) := by
  simpa only [show 5788+(i-5788)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-5788) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5841, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs471 : i < 471
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs475 : i < 475
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<58) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<58) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8]
  by_cases h : i<5841
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5841 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5841) hj
    change Sat f (wantedMask (i-5841))
    rw [q]
    exact outGood f good _ hj
