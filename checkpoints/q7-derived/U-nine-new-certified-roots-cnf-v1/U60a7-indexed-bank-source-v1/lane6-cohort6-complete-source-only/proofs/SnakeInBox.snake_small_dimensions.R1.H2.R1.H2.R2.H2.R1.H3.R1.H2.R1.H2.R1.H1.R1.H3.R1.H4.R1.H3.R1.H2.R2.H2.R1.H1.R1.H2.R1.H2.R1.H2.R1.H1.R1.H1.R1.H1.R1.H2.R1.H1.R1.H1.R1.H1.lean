import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x198e009002800c004, 0x66381d406803201600a004901d8048014004, 0x10e004, 0xdeb892008803500a0030010005, 0xb401a005, 0x6f5c0a002d014808001c005, 0x6f5c08203b01680a4032005, 0xd4d69002680b401d80a4032005, 0x25806c01d80b4052005, 0x342812c05600ec052005, 0x19e905600ec052005, 0x5200ca0580280124052005, 0xd2085200e406102a8124052005, 0x1a1507c82e4076005, 0x1a150fc04001f20f40740360076005, 0x26812408a005, 0x2a812408a005, 0x13c01e007, 0x2b806402e007, 0x67a73760ae01d80c0052007, 0xd8583e4172086034019c076007, 0x2b812408e007, 0x33812408e007, 0x6f5c0a00300100038018008, 0x6f5c0c204f0178080018008, 0x8c02600b002000c8058028008, 0x361614807c82180d006102c013c076008, 0x5200b00500248118088008, 0x5200d00500248118088008, 0x5200ae0550278124088008, 0x5200d0067030815c092008, 0x198e0248048014009, 0xdeb82a40c2009, 0x331c14807501a00c205502480ec02400a, 0x7600b, 0x13405a00d, 0x4b815c03e01780a804c00e, 0x6a6825c0ae01f00a804c00e, 0x4b815c06e01f00bc05400e, 0x25c0ae03700ec05e00e, 0x11e00f, 0x76013, 0x2a814c08a015, 0x12a015, 0x5580bc05802b814808c016, 0x2000f207883a01a00b805802a41440a004c8218050018, 0x4c0218076018, 0x19ba0cc03601aa0b80500220076018, 0xcf40260076018, 0x2000e106e03601a00b8058028814009904402180c0018, 0x10007e03e41e40f107403601a00b8058028814009904402180e0018, 0x2000f107703a01a00b8058028814009904402180e0018, 0x3e20d005c02c01440a004c822010c018, 0xcc03601700a004c8250110018, 0x198c11882e01680a004e0258110018, 0x492018, 0x1800a20430088042019, 0x28009902080ec052019, 0x2800c002080ec052019, 0x2080e406a019, 0x34820c001f00f006a019, 0x2080e406e019, 0x9702800990308104076019, 0x1b930400104076019, 0x5200d006702b8140092019, 0x19ba050826403c01c, 0xcdd663403c01c, 0x7601d, 0x2bc07e030017c09c01e, 0x7601f, 0x50018004101f00f0070020, 0x69042800c00408184070020, 0x50018008002080f8078020, 0x184082021, 0x4c0218082021, 0x1a41060026010c021, 0xcdd8300080022, 0xcf466ec144022, 0x76023, 0x33d20ae038819c076026, 0x19e905701b8076026, 0x5480e4052027, 0x34819e705b02b8052027, 0x14e027, 0xd403a01700ad054823405a028, 0x10007883941a00b805482200e0028, 0x5c02a410e028, 0x6a01d00b80548290110028, 0x2000f907403601aa0b505682a4110028, 0x1b66d8587e02000fd07c83c41d80e807383601a00b805802a4110028, 0xdb36c2c3f01a808003e41d40d805c02a4110028, 0x6a01d00b80548298148028, 0x10007c83d01ce0b705802a4148028, 0x6a01d00b805a82a414c028, 0x4b2028, 0x1b0bd4d84b01e20ed05680ec05a029, 0x2080e406a029, 0x2080e406e029, 0x19bb056021c076029, 0xf905c82a4076029, 0x290067030815c092029, 0x36cdb0b03501a4092029, 0x960152029, 0x7602b, 0x19e705702b005c02c, 0x1a9c06082b014202c, 0x4ba02c, 0xd0a679c15c02e, 0xa804c8258124033819802e, 0x67a45400ac0360194076030, 0x82031, 0xcc606d03580fd07882e016a0ad052023010c034, 0xda03f41f20b505682a4128034, 0x6854168034, 0x4ca034, 0x685416c036, 0x342a2580d403a01ce0ad0548220082039, 0x9640d2039, 0x172039, 0x7a03b, 0x7e03b, 0x2800c0040018408203b, 0x19bb079033809c03b, 0xd8587802000de06c03400c003b, 0x1a4106001c40c203b, 0xd8581980c803b, 0xcf4821c0ce03b, 0x1b0b04301c40d203b, 0x1b93d2081c40d203b, 0xd603b, 0x6a6c3e010007883a01ca0d005482180e003b, 0x1b930f803e41e20e706802b40e003b, 0xe603b, 0xfa03b, 0xfe03b, 0x198d0f8828810c03b, 0x66e810c03b, 0xd85e7a010c03b, 0x38414203b, 0x37af9ba07c82e415203b, 0x1b0b07c830417203b, 0xd8583e419203b, 0xdb283841a203b, 0xdb283c01a203b, 0x6e4c1d603b, 0x8083e41e203b, 0x1b93d2084041e203b, 0x1b0bd4d66ec1e403b, 0x6e4c1e603b, 0x1b0bcdd84041f203b, 0xdc983f81f803b, 0x331e03b, 0x33cc03b, 0x367203b, 0x36ce03b, 0x6f5b72603b, 0x1a9c0640300090040, 0x7e42000ff07883a01a00c105c02800e0040, 0x1b930e003c41820bc05c02800f0040, 0x11407002000c105f02e010e040, 0xe004001f20c105a82b4140040, 0xe004001fa0c105c02b4140040, 0x66ec180040, 0x6904180040, 0x6a68180040, 0x4081c40c2041, 0x1b0b0780380102041, 0x304142041, 0x1a40ca045, 0x18a045, 0x6904190048, 0x1840a2049, 0x1c40a2049, 0x3081640ae049, 0x14409804301840b2049, 0x2c4152049, 0xcdd83c819804c, 0x1ce07f83c41c20d0067831811c04e, 0xd646a6c19c04e, 0x1840a204f, 0x1ac708003fc1f20f207503a01cc0e405c02880ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x1b2059, 0x60010207e03e01e00e0060, 0x4001fa0f907403841b00d506802e0140060, 0x4001fe0f907403841b00d706802e0140060, 0xf004001c20dc06c0340140060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0xdebe6e84620e0068028011c061, 0x9601c2061, 0xd4e69041c8064, 0x1b0b07301f80f8065, 0x36cdb3707503980d4066, 0x1b66d85e7a337606a, 0x1da06d, 0x1de06f, 0x6d941e40f003f01f00e4070, 0xf804001e20e506802b4152070, 0xd484001e20e706802b4152070, 0x4001fa0f907883a01b00d506802e015a070, 0x2210f804001e20e8073834015a070, 0x12c07c02000f10740334160070, 0xd8589904b02480f804001e40f10740340160070, 0x35210007f83e41e20e806c0340170070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x7c02000f107703b01d0070, 0x542070, 0x66ec1a2071, 0xa801e2071, 0x1f2079, 0xd85828c0fc07c, 0x36160f907482a40fc07c, 0x1b0b07303900fc07c, 0x6bd40fc07c, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x118828813a086, 0x6a68144086, 0x7181f20e6070836418e086, 0xdb303501a2086, 0x2a4112087, 0x25c11e087, 0x29c11e087, 0x2bc11e087, 0x31c11e087, 0x33c11e087, 0x1108278138087, 0x1140304142087, 0x7382dc14e087, 0x6a6b376087, 0xd403a01700b00548298148088, 0x2000f907403601aa0b505682a414c088, 0x11e089, 0x2a4132089, 0x19406a0270130095, 0x492098, 0x1f808003fc1f20f106b82e0152099, 0x7c82e4152099, 0x7e02000f90728354152099, 0xfc04001f20e806a82e016a099, 0x7c83641aa099, 0x7c83641ae099, 0x7c83841b2099, 0x6082f415a09d, 0x7f830417e09f, 0x6a681820a1, 0x1a20a1, 0x4601f808003fc1f20df06c02e01520a2, 0x4580f207503981c80a2, 0x22107f83981c80a2, 0x8841e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x8881ec0ee074039c18c0a6, 0x5b82bc1520a7, 0x7382dc1520a7, 0x3c41620a9, 0x7c82e416a0a9, 0x7e02000f9072836016a0a9, 0x4ba0ac, 0x7883b41ca0ad, 0x7e83c41da0ad, 0x7883bc1ce0af, 0x3617a410fc04001f20e8070836016e0b5, 0x7c83d41aa0b5, 0x7c83d41ca0b5, 0x7e83e41ea0b5, 0x7c83dc1ce0b7, 0x7f83e41ee0b7, 0x36cdb0b0fc04001f20ea074035c1aa0b8, 0xfc04001fe0f9074039c1b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x3f41da0bd, 0x3c41a20cd, 0x3c41a20cf, 0x3c41c20d1, 0x7c83641ae0d5, 0x7c83841b20d5, 0x7e83e41ea0d5, 0x7c83841b20d7, 0x3f41ea0dd, 0x7e83e41ea0e5, 0x7f83e41ee0e7, 0x36cdb0b07c83c41d40e9, 0x6d9b6160f3, 0x37ae119, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae157, 0x42a15f, 0x428181, 0x442195, 0x45a199, 0x4521a9, 0x4621a9, 0x4421ad, 0x4421b5, 0x4621c1, 0x43a1c7, 0x43a1cf, 0x4601e1, 0x4381f1, 0x4401f1, 0x4521f1, 0x4601f1, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x542259, 0x37259bb, 0x37ad9bb, 0x34299e9, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x1b0bd6383841b208603881a009203b, 0xcdd85200d00580278124076008, 0x3727b0bd2081a4076029, 0x6082e0152086, 0x4b82480700300082039, 0x4b80e00600164082039, 0x6d9b61622c08003e41d40d805c02a4110028, 0x29006802c012408c044, 0xdb302d010c034, 0x5200e206802a8124032005, 0x1a9c0640288090004, 0x1a9c064028810c048, 0x15007c01f20f107603a01c20ad, 0x6c2f3760b90430198076020, 0x6d9b61610007c83a81b00d005c02c01520a2050026410c028, 0x6c2f3760f9078839c1700a904301c4076039, 0x1b9312e84001f20f107403841b00b805482800e003b]
def ts : List Step := [⟨0x3617ac70a404001f20ea05b82d41600a905202600d006102480ec050004,16,0xb803080860001016c02b805580210052008804b80d901ac02180428002⟩, ⟨0x1b0bcdd83e41e20b8054828013007003400ec050004,68,0x54054c00c802c002a004802200b7016a0534095011d023602e0095815c017202f80ae80ff00e601c401e803b00900118017004a0246049c09401290284011403b807801b20218042814601260250000009201aa04840480141003e02a804681440286031004d0081012e00a401101040098053c001004e020e04fc02f00d2⟩, ⟨0x36cdb0b08003e41d40e106802c01520a2050026410c028,3,0x56807b00f1⟩, ⟨0x6c2c1f20f107082e015a0a903400ec050004,59,0x2a407f001c0274005808681060210030c06c00ff02b601c4023014c015800f0025804c02bc053c040807700f001380a481270250026c09080000110007c0ab008d028e052006c8097005200880a300dd0288050c044802e02be022808c8104012202400a580d6010c021404d0002⟩, ⟨0x36160f9078838415a0a903400ec050004,25,0x4b02b2005004601600000008804b8029011005100a1808902be0008045011902080244048014b01ac0218042809a⟩, ⟨0x6c2c1f20b90548218076019,10,0xaa003c020a023003b8078013405100a18089⟩, ⟨0xd8583e41e20e105480ec050004,76,0x22a043408800fd0206025802d8070005604ec0978131003204e009c813700e6004807f80cd007a02dc0388072008c047405c003c009601300ae014f02c401fc0b08107027c00b8077815f00bc01dc03c004e0244048c093809b01220484048014b0134041008c808a0000022000f8156011a051c0a400d9012e00a4011014601ba035804300850288050c0448002⟩, ⟨0x6c2c1f20f107082a4076004,42,0x4100fc021400d006d003301ec03b40170013007401b806a004c0280053c033006302c6022004480dd000000080148022009c025c06b0086010a0488093809b01220484048014b0134041008c808a⟩, ⟨0x36160f9078838415209904300ec030005,30,0x19010901a805600a0000a00cc00b401a00f601140464091009a01ae025404400af02ae051c0a400d901ac0218042808d001a050c04480ed⟩, ⟨0xd8583e41e20ad054826410c06101d80b4052005,48,0x1a2031809c00500276040807980eb01e801c403980b600be0180030805100180210092012801ae055c0a3814801b202340a300dd01ac0218042809501da01f00238079009201300a7800d011001380a201430112049c04d814b⟩, ⟨0x6f5f6cc19808003e41d00d806882e015a0a904c821808802800c0030010005,9,0x302a800ac02c003501be03e80768037⟩, ⟨0x6c2c3e00f9078836015209904300ec030005,53,0xd8010603200b3800f0160033009100d7003e025c0148022015e055c0a3814801b203580430085011a01f0002005e025a05480768166020e01a80a8004700f201240a20127013601300a7800d028602240270037017a059404c809a0120052c04a8088⟩, ⟨0x36160f9078836015209904300ec030005,32,0xb404ec0978138027205a004d0090012a03b40b3010700d40540023807900920510093809b029601300a7800d02860224044004e006e02f40b28099⟩, ⟨0x1b0b07c83c415209904300ec030005,37,0x740192036002a80df01e805a402f0166020e01a80a8004700f2012403e00bd02ca026404d01270136052c06b8085010c02540a2004c029e00340a18089011001380768037⟩, ⟨0xd8583e415209904300ec030005,40,0x12c03ec08f007b001c04d409e003101b6036807b008a017c01f0063808f02d402100a5014b0244026806b8095011002bc0ab81470290036406b0086010a02340a2014f001a050c04480ed⟩, ⟨0x36160f907802a41320860408104076028,19,0x2280af80a6011e02680a500900296025404400af02ae051c0a400d901ac0218042808d⟩, ⟨0x1b0b07c83841a00a904c8218076028,16,0x2be022804d00900296025404400af02ae051c0a400d901ac0218042808d⟩, ⟨0x1b0b07c83401700a904c8218076019,34,0x3a00c901b0041c02a803e00f802f40b6809901ae02540a20143011203b402f004600700358043008500f001dc0b6003f0072049c04d814b0098053c044004e⟩, ⟨0x6c2c1f20a904c8218076005,34,0x83803e00b002f407a011901be05b80b60071007e00f001c816b01da01dc03c00990134049c04d814b01ae02140430095028801300a7800d02860224044004e⟩, ⟨0x3617a9bcdd89904b024806880ec040008,24,0x30008c05900b000d8046008b80d2017a023c069808e0132052006c8086010a0528091009a0136052c035013e⟩, ⟨0x6c2c1f20e0054826010c03b,70,0x8a810d0220036004b010300de017402a013b025e04c40980087027004e409b80cd00f802f405300990244026806b8095015e00fc039803d008c01a807f8107027c01c40b8005e0074013002701270136052c039003c00f001dc025814f02c400b80a20143011203bc00f8157028e052006c808d012e00a4011008801ba03580430085⟩, ⟨0xd8583e41e20a904c02180e003b,78,0x6f00b100f4025808180ec003a01c0008005d00ae02dc07700b501b804bc0998134026204b008e811b027204d809b815c019a048804d012801ae051804a80af00e600f402300ff020e04f8038817000bc00e8026004e024e026c0a58072007801e003b804b029e0588017014402860224077801f02ae051c0a400d9011a025c01480220110037406b0086010a02280b20171⟩, ⟨0x6c2c1f20f1054826010c03b,60,0x17602dc04b00400174030c05b014c02b60554056008002e40590040809a0292024009400d7028c0254023017000e400f003c0077009605100a1808901de007c0ab81470290036404680970052008806e80d6010c021404500c002e2017801d004c01100138093809b0296053c0b1002e⟩, ⟨0x36160f9054826010c03b,54,0x61804f02060408029805d025c04ec085814c0100031c0b9817100e600f40388046007400f0025804c029e05880170081010801dc03c004e02920528091009a0120049c04d814b01ae055c0a3814801b202340a300dd01ac02180428095011005100a18089⟩, ⟨0x36160f907082a410c03b,40,0x12c047807d8113017801ec03e013d026a031c06d816401ec022804700840294052c091009a01ae025404400af02ae051c0a400d901ac0218042808d0288050c04480ed02de053c0788174⟩, ⟨0x1b0b0fc03fc1f20d806802a410c03b,43,0x19005b805a018603c006701200102052404801280136052c0ab814702900364046814601ba035807680c700f802f40ba80990288050c044814f02440268042014a0228035c042808601e205d004a8088⟩, ⟨0xd8587e01f20d806802a410c03b,50,0x2c806001b0055008f8109021c02580bb010702a000dc0b700af02ae051c0a400d901ac0234076804700f20124026004e024e026c0a580c700f802f40ba80990288050c044814f02440268042014a0226035c042808601e205d004a8088⟩, ⟨0x6c2c3f00f906c02a410c03b,17,0x112012c036008e00f201be05dc089809a0296035c0428086012a02200788174⟩, ⟨0xd8583e41c00d10600218076007,49,0x1a00ea054409f806a0046005c00880b20160046008b812801ba007c04b8029004401b80558157028e052006c80d6011a011c03c80490098022002701270136052c06900c700f802f404c814402860224043012201340210042814a⟩, ⟨0x36161f908003a01a00a904301c0076030,26,0x65806d018203600628082019e04e009d813a028e052006c80dd01ac05100a1808901a4031c043012201340210042814a⟩, ⟨0x1b0b07c82a410c03b,58,0x6080a800aa006c0a70015004202dc05a80f501e802e00bc017a02f2031c055807c017a05d4037004c0000053c0b780f101da05d00a2001f012a050c0a301570110022406e80290044021004c804e012e051c0a400d902940358091009a012004a004d814b011a035c0428086⟩, ⟨0xd85e7a43500e805c02c015a0a904380ec06c034,14,0x7500ff01d0030c038807300fc050c040809a029202400a580e0⟩, ⟨0x6c2c2000f107403801a00c0054821c08203b,51,0x2cc0590025000a03940718028017e0104018004d02f804bc09c80cf018a0020083806a02a000dc030006100a200e802b0076014a011803c80490086011403b807800ce01380a400d901ac02180428124024a049c04d814b0004041005e8099⟩, ⟨0xd8581840ae04901d80a4010005,11,0x1f4005801e015a04a004d814b01560194040809a⟩, ⟨0xd8583e41e20e0068030015203b,52,0x168032004180960270032809d811a022202dc0bf00b601a800840a0000900ca019802b01460116051004e00a40144028c0be80290044020404b81470290036406b0122013402400920128011a035c0428086000405ec0488020017a026404d814b⟩, ⟨0x1b0b0f803e41e20d005682a40e003b,7,0x3600640083010a02180a58091⟩, ⟨0x1b0b0fc83e41e20d006082a408003b,31,0x45804b009e013a01a40c00008018a033c0990138027a04ec0a3814801b2049004d814b01aa035c04280860004024406a014000cc0158046017b⟩, ⟨0x3617ac70fc04001f20e805c01580a803b,9,0x111016c02dc04d00d9010c0214048014b⟩, ⟨0x1b0bd4d03e41e20e006802a408003b,35,0xd800380f701c2028004f00bf026404e40c000090084051007c80e9028a010c0228124024c026c0a580d50004038004880bd013203500a0006600ac02300bf817b⟩, ⟨0x1b0b07c83c41a00c105682a408003b,22,0x7c00e6012c03dc050809e013e039c0990138027204dc0c0014b01aa024406a014000cc0158046017b⟩, ⟨0xd8583e41e20e006802a408003b,28,0x30405f800600aa028800240c201460306060404201240250023406b8085010c00080488020017a026404d814b00ac02300bf817b⟩, ⟨0xd8583e41e20e006802b015203b,55,0x1a00130006018c038c014002f01a002fc0968138027a04f009d811a030402dc05b017e028c0030055014502880024031008400f0019c04c00d902480494094008d01ae0214043000201c0024401000bd0132026c0a580d40280019802b008c02f6029c0c2817f⟩, ⟨0x3617ac7d2087e02000f905c02a40c203b,16,0x30405f800600aa010804a004680d7010a021800100200136052c02b017b⟩, ⟨0x1b0bd2008c44440f907003401700b005682a414003b,35,0x43c08080d800a403180800024004e03a803580e201c8038c01400bf009a050c0a2007800ce013804c00d6024a026c0a580d7010a021807000bd013201580bd812f⟩]
def os : List (Nat × Nat) := [(349,0x3617ac70a404001f20ea05b82d41600a905202600d006102480ec050004), (350,0x1b0bcdd83e41e20b8054828013007003400ec050004), (351,0x36cdb0b08003e41d40e106802c01520a2050026410c028), (352,0x6c2c1f20f107082e015a0a903400ec050004), (353,0x36160f9078838415a0a903400ec050004), (354,0x6c2c1f20b90548218076019), (355,0xd8583e41e20e105480ec050004), (356,0x6c2c1f20f107082a4076004), (357,0x36160f9078838415209904300ec030005), (358,0xd8583e41e20ad054826410c06101d80b4052005), (359,0x6f5f6cc19808003e41d00d806882e015a0a904c821808802800c0030010005), (360,0x6c2c3e00f9078836015209904300ec030005), (361,0x36160f9078836015209904300ec030005), (362,0x1b0b07c83c415209904300ec030005), (363,0xd8583e415209904300ec030005), (364,0x36160f907802a41320860408104076028), (365,0x1b0b07c83841a00a904c8218076028), (366,0x1b0b07c83401700a904c8218076019), (367,0x6c2c1f20a904c8218076005), (368,0x3617a9bcdd89904b024806880ec040008), (369,0x6c2c1f20e0054826010c03b), (370,0xd8583e41e20a904c02180e003b), (371,0x6c2c1f20f1054826010c03b), (372,0x36160f9054826010c03b), (373,0x36160f907082a410c03b), (374,0x1b0b0fc03fc1f20d806802a410c03b), (375,0xd8587e01f20d806802a410c03b), (376,0x6c2c3f00f906c02a410c03b), (377,0xd8583e41c00d10600218076007), (378,0x36161f908003a01a00a904301c0076030), (379,0x1b0b07c82a410c03b), (380,0xd85e7a43500e805c02c015a0a904380ec06c034), (381,0x6c2c2000f107403801a00c0054821c08203b), (382,0xd8581840ae04901d80a4010005), (383,0xd8583e41e20e0068030015203b), (384,0x1b0b0f803e41e20d005682a40e003b), (385,0x1b0b0fc83e41e20d006082a408003b), (386,0x3617ac70fc04001f20e805c01580a803b), (387,0x1b0bd4d03e41e20e006802a408003b), (388,0x1b0b07c83c41a00c105682a408003b), (389,0xd8583e41e20e006802a408003b), (390,0xd8583e41e20e006802b015203b), (391,0x3617ac7d2087e02000f905c02a40c203b), (392,0x1b0bd2008c44440f907003401700b005682a414003b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 349 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2e016f4b325902c715e0aee54e292940c9f24bb25b92d895849c24d926490244d21c10b479a3c51bf0de86e236e1a98bc85c82cd15a0a944f627813b89d84181fa0f2071838a1c30de069433e12b095049824a10007f83e81f20e804f82580ee071019009401e002 else (if page<2 then 0x608303d802bfa5fc2fc57d4be35f12dc96d6b5d582ab2958ea96540293d47ca1a50b258929892449024551988c2457a2b90ee86e4282101072837419a09504281f40e204d00e7ee3f29f48f907b83db9d3ce9473c38e1c1ce0a6c83609ab8cf466131e1844c1a5cc else 0x85041aa0d3046818c0c1fd6fba7c63dd9ee6f6876ebb65d98e606f336f5b6edad6d63689ae4d6e699b4a19f2ce8673b395988cc2653b27592cc7b6273135898c4b625312188cc44621b109882c3f61e30ed874c33618b0b184cc24611307d83cc1960ab04d824c11)) else (if page<4 then 0xaf5576eb655afad0d656b27570aa754caa6352fa8c5452a25510a7a52127913c09d14e766e734c99f4cce61d30c9854c2660b2ea962cb0e5632aa941ca0a4dd269933c99a4c922490e48063eb1ec8f5472a37d1ba8d646a633719a8b5c5a62c114788043e61c90b1 else (if page<5 then 0xd10686b427a12d08e83f4039ffcfee7f33d39bccd2667730196ecb365932ab946ca1e4271f18d2c5fe27f12588bc35e13f04381cc085fa6fa97d0be55f1ef717aabcddc32deb6f2b785baadc36d8b6adb16d876c0b5ada56d09681b37d8eec71633b0c5852c1f5eb else 0x1c93e49724791bc72e2f71738b7c51e276db76d9b69d746b9f5bbacbd216907481a3bd1ce8e346da35d19e8c345fa22))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6728 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6728 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6728 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6728 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6728 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 12, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 332) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg332 : ∀ k : Fin 2, 6832 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 6884 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (332+k.val)-6832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 334) : 6832 ≤ seedRef (i) ∧ seedRef (i) < 6884 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-6832) := by
  have h := origin3Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6832 ≤ i) (hi : i < 6884) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-6832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6832+(i-6832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-6832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg334 : ∀ k : Fin 2, 6884 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 6945 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (334+k.val)-6884) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 336) : 6884 ≤ seedRef (i) ∧ seedRef (i) < 6945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-6884) := by
  have h := origin4Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6884 ≤ i) (hi : i < 6945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-6884) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6884+(i-6884)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-6884) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg336 : ∀ k : Fin 3, 7012 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 7072 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (336+k.val)-7012) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 339) : 7012 ≤ seedRef (i) ∧ seedRef (i) < 7072 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7012) := by
  have h := origin6Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7012 ≤ i) (hi : i < 7072) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7012) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 7012+(i-7012)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7012) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg339 : ∀ k : Fin 10, 7231 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 7316 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (339+k.val)-7231) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 349) : 7231 ≤ seedRef (i) ∧ seedRef (i) < 7316 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-7231) := by
  have h := origin10Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7231 ≤ i) (hi : i < 7316) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh10) (i-7231) := by
  simpa only [show 7231+(i-7231)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt10 (i-7231) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7316, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs334 : i < 334
  · by_cases hs332 : i < 332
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
  · by_cases hs336 : i < 336
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs339 : i < 339
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 44 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 44, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<44) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<44) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State11]
  by_cases h : i<7316
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7316 < 44 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7316) hj
    change Sat f (wantedMask (i-7316))
    rw [q]
    exact outGood f good _ hj
