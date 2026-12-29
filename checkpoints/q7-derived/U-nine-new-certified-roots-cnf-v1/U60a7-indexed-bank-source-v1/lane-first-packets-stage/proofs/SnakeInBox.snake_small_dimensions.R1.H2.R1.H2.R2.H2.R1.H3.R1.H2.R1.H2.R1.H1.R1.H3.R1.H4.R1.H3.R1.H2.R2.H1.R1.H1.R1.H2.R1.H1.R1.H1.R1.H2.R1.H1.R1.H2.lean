import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0x36c144004, 0xe005, 0x6f5c08802400a0030010005, 0xdeb81540880350168030010005, 0x6f5c08802d0148050010005, 0x6f5c0ce05502480d4018005, 0xd20684c3300f906c028013208802a806002a005, 0x2a806402a005, 0x2a807402a005, 0x198c0cc0360170096044015402a005, 0x1680a404a005, 0x150019404a005, 0x32815408a005, 0x25811888881f20f1077039c18c0a904f023810e006, 0x12805401a006a03001680a4032008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0xa2009, 0x6f5c0c205c01e007402800c, 0xa200d, 0x9702b80dc03001780a804c00e, 0xd0a679c25c0ae03700f804c00e, 0xa200f, 0x5580ec05e02c015c08c016, 0x12e017, 0x1a80cc03a01b00b805802a41480a004c822010e018, 0xe806c03401920c205c02c01440a004c823010e018, 0x45a0e806c03401920b8050026410e018, 0x337426412e0284132018, 0x492018, 0x2080e4052019, 0x19ba04f027003c01c, 0x3e810407a01d, 0x3e81840ba01d, 0x2080fc05e01f, 0x33d19b915006a01d00e50530220050022, 0x33d19b90540288050022, 0x34dd9bb0600100074022, 0x1b94d7ae9b810c022, 0xcf466ec144022, 0x1b6023, 0x6f5c0e806c0340194088024, 0x3280b4052025, 0x5680b4056025, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0xcf466ec150028, 0xcf466ec162028, 0x4b2028, 0x2080e406a029, 0x15009f84b00ae0260104072029, 0x6d8194092029, 0x34819c092029, 0x36cc0a303881a80d2029, 0xd0a679c15802c, 0x4ba02c, 0x1b93cde66342800fe07e030013c09c040010407002d, 0xdeb81f40e806c030815408202d, 0x7682f415a02d, 0x9f81e20db068033c14602e, 0xd0a679c15c02e, 0x3f810407e02f, 0xa2031, 0x1a40d0986d01e80bc05c02c8148034, 0xd20684c168034, 0x4ca034, 0x3a81940aa035, 0x172039, 0x6d830008003a, 0x1b0a067016809c03a, 0xd3668fc17403a, 0xd37690417403a, 0x18a045, 0x18e047, 0x1a9cd368320184048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x36c0d0049, 0x192049, 0x3595a9b067033009c04c, 0xdb289603980e506d83340e004c, 0xf9078836c19a0b505682a411004c, 0xe603701a00cd065031011804c, 0xe603941b80d0066832811804c, 0xe603b01b80d0066832811804c, 0xe603c41b80d0066832815a04c, 0x7301e20db068033415a04c, 0x7301e20e506d833419204c, 0xd646a6c19804c, 0xd656a7419804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x1d00de06c034019e0ca064828810e04e, 0xe703781a00cf065031811c04e, 0x1ac8d4d87381dc0de068032811c04e, 0x10e83b81b60d0067830814404e, 0x6b2043a0db068031814404e, 0xd646a6c19c04e, 0xd656a7419c04e, 0x4fe04e, 0x1840a204f, 0x1c40a204f, 0x9f819e04f, 0x1c40c2051, 0x6b2b4da0ce06403080c2051, 0x7881c40da051, 0x7881c40de051, 0x1a2051, 0x1b60d906482640f0054, 0xd7a6b1c1a8054, 0xd7b6b241a8054, 0x3081640ae055, 0xd7a6b741ac056, 0x3f81840be057, 0x1b605b, 0x1fc0fc07001980c8060, 0xdca03c01d40e0038019c0c8060, 0xe4070036c0c8060, 0x6e501e00ea07001c00ca060, 0x6d981d40e607203800d4060, 0x7801b60d8068028c132060, 0xd916c2c3c00db06c0340132060, 0x7801f20e106d8340140060, 0xdb36bd41c0060, 0xd916c2c1c0060, 0x6cd81c0060, 0x36ca1f007603a01b60d005802040e4061, 0x36cc0ea05181a80cc064, 0xf806d81e00cc064, 0x36160fe07e036c0cc064, 0xf006d81cc0e0064, 0xd7a83901b6064, 0xd9c6c2c1c8064, 0x6d881d4064, 0xce065, 0xd6065, 0x1b94d8583c00e0065, 0x1ca065, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0x1b6407503980d4066, 0xd6067, 0x3591a9bd0a036c1a00aa05301c40de067, 0x1ce067, 0x1d2069, 0x1b6407503981c806a, 0xdb26cdc1d406a, 0x6d8c1fc0fc07903c00e006b, 0xdc983f81f806b, 0x1da06d, 0x1de06f, 0x3c210007903c41d40e807303601a00c90580288110070, 0x8003c41d80e806802e01600a90530290110070, 0x10007883b01d00e106d8360140070, 0xf804001e20ec0740340160070, 0x1b6512c036c162070, 0x25808003c41d00e106d836019a070, 0x7c02000f107703a01a0070, 0xdb283c01b6070, 0x36ca0fe07e03c81e0070, 0x542070, 0x7883bc162071, 0xa801e2071, 0x6e4c1b6073, 0x1ea075, 0x1ee077, 0x1b9308083c4182078, 0x36ca0fe07e03e01e4078, 0x1b9307f03f01f0078, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0x66e81b6086, 0xe403e41ce0d80680324110087, 0x264112087, 0x33c11e087, 0x31c12e087, 0x146087, 0x31c14e087, 0x67832418e087, 0x73832418e087, 0x73833c18e087, 0x8881d00e706c0340192087, 0x13f07381e20e7068033c194087, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x6a01d00b805802a4146088, 0x5400f106c03401920c405c02a4146088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0xe403a01ca0d80680334192088, 0x324132089, 0x4440e806c03401920c6061028812408a, 0x1b608b, 0x22906602b013808d, 0x14208d, 0x33415a08d, 0x76833418a08d, 0x33c15e08f, 0x16208f, 0x77833c18e08f, 0x1b6093, 0x6d817c0b805b82c814c096, 0x304142099, 0x384142099, 0x39a0f1074036c1b00d00668324144099, 0x3500f907882a4146099, 0x7c82e4152099, 0x7e02000f907b0324152099, 0x7c82e416a099, 0x3900f9078832418c099, 0x7c8364192099, 0x7501f20e506d835419a099, 0x7083641aa099, 0x7c83641aa099, 0x7801f20f1070836c1b0099, 0x7c83841b2099, 0x1b609d, 0x37c0fe06002fc15c09e, 0x1b609f, 0x13f08741b60d006783181840a2, 0x8841e40ea07303901840a2, 0x8a41e40ea07303901840a2, 0xcf466341b60a2, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x1ca0a3, 0x1ce0a3, 0x33180a3, 0xdeb68ff3d00a3, 0x35ea0a3, 0x6e536160a3, 0x37240a3, 0x39418a0a5, 0x4b20a8, 0x7c83a41920a9, 0x4ba0ac, 0x7883b419a0ad, 0x7883b41ca0ad, 0x3dc0fe07803bc1cc0ae, 0x1620af, 0x9f839c0f106d834019e0af, 0x2a00f803e41e20e8072838419a0b0, 0xa801e20b1, 0x12e03e41720b5, 0x7e02000f907b03a01b00b5, 0x3ec0fe07b83981ac0b6, 0x7e02000f907a03a01b00b8, 0x1b60bb, 0x26412e09201c00c0, 0x8083e41e20c1, 0x3980ec06d834019a0c4, 0x1c407203501900c5, 0x1c407203501980c5, 0x6b833c1920c7, 0x1af507c83a41b60c9, 0x7c83c41d20c9, 0x1b60cb, 0x7883b41ca0cd, 0x7883bc1ce0cf, 0x1ba0db, 0x1be0db, 0xd7a83981c80db, 0x1d60db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x33700db, 0x33cc0db, 0x34de0db, 0x35340db, 0x6e4b6160db, 0x6f5b6ca0db, 0x36ce0db, 0x372a0db, 0x8083e41e20e1, 0x6d881d40e4, 0x36cdb0b07c83c41d40e9, 0x5420f0, 0x37ae129, 0x37ae12f, 0x37ae141, 0x37ae157, 0x450199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421b5, 0x4501b7, 0x4501bf, 0x4381c5, 0x4421c5, 0x4381c9, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4461cf, 0x4521cf, 0x4601cf, 0x4421d5, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521ef, 0x4461f1, 0x4521f1, 0x4581f1, 0x4501f7, 0x4501f9, 0x4581f9, 0xa844b8248, 0xa804b8258, 0x4fe25c, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x35edacb, 0x6e53647add, 0x3615af5, 0x3645af7, 0x366db0b, 0x36c9b0b, 0xcf406a01f20db05182640a2049, 0x6d83541840a304c81e00a203a, 0xd8508741b60d0064828809c03a, 0x6d83541920c204c81e00a203a, 0x1a6d0f0036c1b00c806102640a204f, 0x6b23537a6d0660320184051, 0x6c2f53a0f1073836c1b00c205102640a204d, 0x6c2f4da0f907883901b60d8066832018409904381800a204c, 0xd36e9001e20db06c03541900c205102640f0051, 0xdc969b41e00db0640308144051, 0x67a01f20f006d828813207203501900a2049]
def ts : List Step := [⟨0x1a6dcf403e41e00db06c03541900c205102640c8051,28,0x27a036409f805c00fa017c03580a202b8021c0ac815602a8012c0b3806f02ae05680ac015502a6045408c80a7013005980888110⟩, ⟨0x353a0f006d83601840a204c821c0ca051,22,0x70813e017201f4033006700d601a4046010d02b205580aa006f02ae05680ac015502a6045408c808d⟩, ⟨0x6d83601aa0c204c81e00a203a,43,0x38409f00b900fc011804800d100ce0230051807a009a013c027004b02d202280b40098015805980b2806f022201d8088010f021c04640238151029e044c058002802bc05400a90048022803fc0148160⟩, ⟨0x36c1aa0c204c81e00a203a,26,0x42008b01220258040804e009605500ab0159022c02ac05600db01b405a80b001110220043c087004702a2053c08980ff⟩, ⟨0x6bd7591a6dcf403e41b60c204c81900a2049,23,0x27408d00d101ba042404a007f02c4059c028004f009c014408c011501da029c04c011602b204440880087⟩, ⟨0xd6407841d00e506d83601920c2051022010e051,13,0x5d00ca016c05b80c3018a04c40a0014100de03380630115⟩, ⟨0x6bd7591a6dcf4036c18409903c01900a8051,30,0x30006500d001f40b6810600e0012c0b6008700de0430084015802aa054c08a80ed02a802c8013811400520464055815c02b2043c0888110⟩, ⟨0x1af5d64039c1b60c904c81e00a8051,27,0x1f4034014000c804bc05d00b801620418038006f02b005540a9811501da02c8013811400520464055815c02b2043c0888110⟩, ⟨0x1a6dcf4036c1a80c204c81e00a8051,37,0x16401ba028c03f804f00980138025816202de023c046808a02dc0260055811602b8056c0aa002702b201c803881110220043c0870114023000a40ad015802aa054c08a8119⟩, ⟨0x6c2f4db9e807c836c1b00cd06102640a2049,29,0xf902c8051805800fa028200a0051807d010003b80ae006f02220440087802902b005540a9811502320144027004c0148013c04a0050⟩, ⟨0xf907883b01d00e106d8360132070,3,0x27408d00d1⟩, ⟨0x69001f20f1072836c1b00cd04c821c0e006002a813009200c,31,0x18020811700a80258079814c004a00c401a8091010201dc0b901090222044008701120052053c089815002a4029004a0050016a0000059008d⟩, ⟨0x69001f20e506d836019a09904381540a2049,17,0x167012e02180b98089011a00500888110021e04380a80152009c013002780b5⟩, ⟨0x6b201f20f0072036c1a009904381c00c004e,18,0x3f013e01a2019004080b9012c025404b80a2022204400878065022a02d408d810e⟩, ⟨0x1e107883901b60d0067830814404e,7,0x42803180e2027c04fc087810e⟩, ⟨0x4fc25807c83c41ce0db068033c152087,11,0x3809d013c017602e408500e0021002cc0010000⟩, ⟨0xd6469001f20db06c033418409904381540a2049,27,0x23c0458177004a00c401a008a010201e406e017602ea05d005a806f021c044808c002902a00548027004f00ce01940268115⟩, ⟨0xcf403e41b60d805182640a2049,6,0xa0012600f80574037804e⟩, ⟨0xf906d836019c0c204c814409203a,22,0xb88052008c01d80a80152009004500238151029e044c07f815702b405600aa8153022a0464026004d⟩, ⟨0xd36e9003c20f906d836019e0c204c81540a2049,36,0x2b202140ab003502c400900ba008d01c602d805c80e1024e04f80a0806f02220440087810e0224045402880a4009e02500280067009a02c8058002802f205400a90029⟩, ⟨0xf906d836018409902a814409203a,28,0x2f005880ab015900fa05ec0bd00b0005005e4037802902a00548024011402b005540a981150232011c0a8814f022603fc028804e⟩, ⟨0x34800f9070036c19a0a204401c00c806002a813009200c,27,0x15002080f3000c053008b80250062025801a809100f001dc0888110021c04640890029029e044c0a8015200a002900408001⟩, ⟨0x69001f20e006d833c19a0a204c81540a2049,27,0x5dc0128031011e01e801a008b011405f405900b000500050037810e0232044808c002902a00548026004f00ce0134040804e⟩, ⟨0x7c836c18409902a814409203a,33,0x9800f603bc07500e902fc05880230156010001fc06e817c009a0138028811100ec04400870118009004500ac015502a6045408c804702a2053c08980ff⟩, ⟨0xcf466ec3500f9064828c132028,6,0x5f00d401e400c001780c4⟩, ⟨0x22907c836c1a00c9054828c13204e,19,0x18807b00cc01ee02f806980d401e404440860108022a03a80ab00ed0188049c09d8144⟩, ⟨0x9604520db06802c414604e,21,0xf6014a018804f80cc01ee0430084011502ac03b404a809801de044408800e901d4043809d8144⟩, ⟨0x1a40d0986d01780b805181b00d006502a811005a029,11,0x10002180a8005400ac07280e801d805400a90151⟩, ⟨0x68501b60ae05682a0146071033814405a029,28,0x58004000a802e012400fc00b801200de045407300e702ac03b408f011f01d805400a8814f006c026007781110220046001e8113⟩, ⟨0x1a4011887303680f006d833c19a0b0054028c14008802a8144088029,41,0x440022060c0158083030800ec04c80cb00ae02f406480f3007000d802f814c0144047401f801200de042c0840118023c03b00a8015202a2053c0898095013003bc088811001d203a808700f1⟩, ⟨0xdeb81d00d8068032811005a029,2,0x15002b⟩, ⟨0x69004fc2310fc07303901b407c83a01c20db06c033c19a0c905802a01460a004401540a2029,46,0x16802e0106061805400a901fc03f007d8041001e00780a5803701e60164037006d014c00d802f80a0023400f00c2804a00920308060803f002401bc0870118013003bc0888110023c03b00a8015202a2053c08980f1⟩, ⟨0xd2003e41b60cf066832414609903001540a204e,46,0x64805501e6012402f814c030a028808e8107030e0608078818100ce042c08400950188034403d80ea013003bc088811001d2043808c0143025404d409f8131029405080c00127028201f006c006f016002d40a80152⟩, ⟨0x69001f20db06783341920a304c81800aa051,22,0x79814d00b2028c035005d00d206200878095013003bc088811001d203a80870135027e01f006c006f⟩, ⟨0x34800f906d83341920a304c81800aa051,28,0x14003c408d010701a6028c03480650312049c0a0807c00f601bc0878118022a05580768095013003bc088811001d203a808700d8⟩, ⟨0x27e074036c1a00cf06682a0146078038018409803a,50,0x198039004c02a804f008201f0051c09c8137026803d002c00f30070053001780f101c0037808581080052053807580b0016a029c09000ec02a00548024011401fe05440a7811301f4028c04a809801de044408800e901d4043808780a4⟩, ⟨0x4b810107883801b60a303c00e805a029,29,0x100003c010800f80320072009805500af01c0044406f01100052053807580ef016002d409000ec02a00548024011401fe05440a78113⟩, ⟨0x1f20db066832414609903c01540a203a,98,0x3a8018015c006405680cf0074037c01300d0017802a006680ca013203f405480fe0142027006a818c00e600c403a014c020a012801b80f301ae03e002c80dc028a04c809c8135029205200a0812c025604980940124024a02fc0c080d301a8062c08380fa008c019c05180a400d00178035818a00de038003b010f005205540a9811501ca039807400ed01dc046405800b5024203b00a801520090045007f8151029e044c04a809801de044408800e901d4043806200d8⟩, ⟨0x7c836c1840a304c81e00a203a,42,0x608104026204b80838141027e028c03e005f00bc016c0c680d80188012c04a81540130055807780ed01d403a403781110220043c087011502fe05c00b5804702a2053c089815002a4012008a00ff⟩, ⟨0xf083e41e20db06c03241840a204c821c0e0051,30,0x29006800bc01fc0ab011a018605b405b809b01c6035c08380b100de043c087011802ae05680ac015502a6045408c80b201f402900988141⟩, ⟨0x353a23111483e41e20db06c03301840a204c821c0e0051,32,0x18e03d405e817201a202cc071807f00cc058c02f005d00b801bc06f010f02ae05680ac015502a6045408c80b201f4029008e015902ac055008c010e⟩, ⟨0x1a9dd368a804421f007c83c41b60d806683201840a204c821c0c0051,13,0x16302c8038807c807f021e03e808e015902ac055008c010e⟩, ⟨0x36cba6d0f083e41e20db06c030814409904381c00a2048,42,0x6000d401e003c40810053021202d80bb00e100ce01b0034005e0322064008e015902ac0550025818f028c049c09a8143027c050409f806f021c04600ab815a02b005540a98115023202c807d00a4⟩, ⟨0xa804520f907883a01b60d006783341840a204c821c09c04c,24,0x18003c006a010201e204240a600b601c603cc03080bb00b204ec09b012702180420087810e016403e803380b3⟩, ⟨0x37afa14cc609643300f907883a01b60d806682c014c0a404c82581100550288130088005,13,0x59006e04d400281250014030006a00f1006200480378113⟩, ⟨0x1b65d2066303300f907883a01ca0db06c033418a0a604c825811007002a8144098005,25,0xa01ac00140208024000804a401c01380298014c0ca00f00092005000901120052053c089815002a403e80520117⟩, ⟨0x6e4f6ca0f907883941b60d8064031c18409903c01c00a203a,88,0x2600840048022015a00800570023007c0058022802e015400f404f0024013403e00a3812900c604e409b8138026804080ca80b60168005c00a00e001bc04480720001016403e808f811700ce04880c9811c021c01980b080a400de023804c01110220056c0ac810900b8017803f815602a803700c900b0005000a40c7011802ae05680ac015502a6045408c804b02fe05c00b5804702a2053c089815002a4012008a00ff⟩, ⟨0x3727b6507c83c41ca0db06c032018409903c01c00a203a,68,0x10006806a000501e001240788031019000dc081005300ac016409a012401c2065808480120216042000080b201f4045c03381220326017002f007f01b804700ac815602a80460087006602ae05680ac015502a6045408c804b02c206480bf817002d6011c0a8814f02260290058002802a00548024011401fe00a40c7006f⟩, ⟨0x1b93db283e41e20db06c032018409903c01c00a203a,63,0x1540640103000e04d0096800800c6000c085000c001a043404381970244064c02e005e023801fc0ac815600cc05500b0804b00280048037810b0210043808c015702b405600aa8153022a046400080b20148045c06e0192016000a0014818e02fe05c00b5815002a4012008a004702a2053c08980ff⟩, ⟨0x690342619807c8360140099044015402a005,2,0x38008⟩, ⟨0xdebece03980f907403901c00db06c03341920c406102881320550288130074024,37,0x6802be01dc044000d00060664049812301c40320099812f026001540608014002401bc088810b02100440087810e029e044c00080b2016000a00a801520090045007f8029⟩, ⟨0x1bd7d9c03e41e20e006d836019a0c9061028813207002a814409803a,41,0x9e0194051c080801b0038040000e801e0010010800280040092066806a000b01e200c40a6003701e6016402d00140024044c00080b0005005400a90048022803fc01480fa01480348083806f⟩, ⟨0xe8070036c1b00c9051014409a03a,22,0x40004600c0017802e806f021801d8084015802aa054c08a8119016000a00a801520090045007f8029⟩]
def os : List (Nat × Nat) := [(360,0x1a6dcf403e41e00db06c03541900c205102640c8051), (361,0x353a0f006d83601840a204c821c0ca051), (362,0x6d83601aa0c204c81e00a203a), (363,0x36c1aa0c204c81e00a203a), (364,0x6bd7591a6dcf403e41b60c204c81900a2049), (365,0xd6407841d00e506d83601920c2051022010e051), (366,0x6bd7591a6dcf4036c18409903c01900a8051), (367,0x1af5d64039c1b60c904c81e00a8051), (368,0x1a6dcf4036c1a80c204c81e00a8051), (369,0x6c2f4db9e807c836c1b00cd06102640a2049), (370,0xf907883b01d00e106d8360132070), (371,0x69001f20f1072836c1b00cd04c821c0e006002a813009200c), (372,0x69001f20e506d836019a09904381540a2049), (373,0x6b201f20f0072036c1a009904381c00c004e), (374,0x1e107883901b60d0067830814404e), (375,0x4fc25807c83c41ce0db068033c152087), (376,0xd6469001f20db06c033418409904381540a2049), (377,0xcf403e41b60d805182640a2049), (378,0xf906d836019c0c204c814409203a), (379,0xd36e9003c20f906d836019e0c204c81540a2049), (380,0xf906d836018409902a814409203a), (381,0x34800f9070036c19a0a204401c00c806002a813009200c), (382,0x69001f20e006d833c19a0a204c81540a2049), (383,0x7c836c18409902a814409203a), (384,0xcf466ec3500f9064828c132028), (385,0x22907c836c1a00c9054828c13204e), (386,0x9604520db06802c414604e), (387,0x1a40d0986d01780b805181b00d006502a811005a029), (388,0x68501b60ae05682a0146071033814405a029), (389,0x1a4011887303680f006d833c19a0b0054028c14008802a8144088029), (390,0xdeb81d00d8068032811005a029), (391,0x69004fc2310fc07303901b407c83a01c20db06c033c19a0c905802a01460a004401540a2029), (392,0xd2003e41b60cf066832414609903001540a204e), (393,0x69001f20db06783341920a304c81800aa051), (394,0x34800f906d83341920a304c81800aa051), (395,0x27e074036c1a00cf06682a0146078038018409803a), (396,0x4b810107883801b60a303c00e805a029), (397,0x1f20db066832414609903c01540a203a), (398,0x7c836c1840a304c81e00a203a), (399,0xf083e41e20db06c03241840a204c821c0e0051), (400,0x353a23111483e41e20db06c03301840a204c821c0e0051), (401,0x1a9dd368a804421f007c83c41b60d806683201840a204c821c0c0051), (402,0x36cba6d0f083e41e20db06c030814409904381c00a2048), (403,0xa804520f907883a01b60d006783341840a204c821c09c04c), (404,0x37afa14cc609643300f907883a01b60d806682c014c0a404c82581100550288130088005), (405,0x1b65d2066303300f907883a01ca0db06c033418a0a604c825811007002a8144098005), (406,0x6e4f6ca0f907883941b60d8064031c18409903c01c00a203a), (407,0x3727b6507c83c41ca0db06c032018409903c01c00a203a), (408,0x1b93db283e41e20db06c032018409903c01c00a203a), (409,0x690342619807c8360140099044015402a005), (410,0xdebece03980f907403901c00db06c03341920c406102881320550288130074024), (411,0x1bd7d9c03e41e20e006d836019a0c9061028813207002a814409803a), (412,0xe8070036c1b00c9051014409a03a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 360 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x4029f18f7a7ba3c59d7cea273c39b1bacda86d335b1ab4d286923469890c425f82f69788b785ab2d49638af2578275133898449b22190a884c3fc1fb8fc477e3981900b905b82d014a09484162090fe85bc2420e506c027813009304802040a204c024010007803a else (if page<2 then 0x65eb2b192ec93642b1f98f6c7863bb1497a2bca5d9aec5760bad5cb2e35714b825bf2d85694b485a2ad0d684b3b59d2ce5664b19574aba15caae15702b755a6ad15602afd576ab45542a554f4a7452e296d4b2a5852a290d4388fb47d23751ac8cd43421650ac854 else 0x75dbae9d4cea574eba65d2ee95749ba25d04e79737396dcb2e4970d3851c1ae03700b7f1be8dee6f0b755b92dc06de36e5b70daf6d1366db16d836c135edae6d676b03565aaed5069db4c9a5cd22690347da38d16688b435a18d07682b4059eccf0671b31997ecbe)) else (if page<4 then 0x8e3c6b232318c8c345b22c915d8ac455e29d14a89dc49e20d0d785842be15d0ac855c29a14b0a084f427613909b84ac24e12107182bc14e06503181740b6055029812c062027012805c02a00d0057dcbdd5eb6f577ab3cc9e5af2578f3c29e00ee576bbb59da2ebc else (if page<5 then 0xa6d53669794b4a5952c695f4aea56d2b29554a9a51528694149ea4ed24a923488a3bd1be8ab454a29d14a8a3450a21d1067c93a99be4da26653199834bea5e32ef9774bb65d72ea974cba25cd2e59724b8e5c52e19704a8e52d28894049ee49d237916c8923f31f0 else 0xb4dda6ad3368fb475a2ad11686b3dd9d6ce755aaacd562aab554aa95546aa154faa75506a8153fa9f54f2a35516a88541ea0d500a7ad3d29e74eea6f53769b94db))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 29, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5474 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 349) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg349 : ∀ k : Fin 11, 5720 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 5788 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (349+k.val)-5720) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 360) : 5720 ≤ seedRef (i) ∧ seedRef (i) < 5788 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5720) := by
  have h := origin6Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5720 ≤ i) (hi : i < 5788) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-5720) := by
  simpa only [show 5720+(i-5720)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-5720) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5788, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs349 : i < 349
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin6Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<53) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<53) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7]
  by_cases h : i<5788
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5788 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5788) hj
    change Sat f (wantedMask (i-5788))
    rw [q]
    exact outGood f good _ hj
