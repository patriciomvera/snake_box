import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x22009002800c004, 0x10e004, 0xcc60248114004, 0xe005, 0x6f5c08802400a0030010005, 0x6f5c0ca04d0120050010005, 0x1bd7d0a09204460db063021c0ca04e0220050010005, 0x1bd7cdd036c09e03000c8054010005, 0xdebeb274282480e7839c1b60870328064010005, 0x6f5c09e04d0178080010005, 0x6f5c0aa04401a80b4010005, 0x64012005, 0x37af9ba06d813c0880300120064018005, 0x5401a005, 0xb401a005, 0x13401a005, 0x1bd7d6468504901cc078836c01a005, 0xdebe8533ce2480560110028005, 0xe806402a005, 0x1a806402a005, 0x2a806402a005, 0x1af4d2007501f20db04c807402a005, 0x9402a005, 0x11402a005, 0x6b273180e106c832402a005, 0x8c026006a029010006402c005, 0x6f5c0ca05501680a4032005, 0x6bd337598c08c036c1b20c904c00e0040005, 0x1680a404a005, 0x124019404a005, 0x4b00ca04d01d80b4052005, 0x66302300980308154070005, 0x2a813408a005, 0x32815408a005, 0x1ac8074036c1b00c6056819408a005, 0x1af4d4d85301a80cc03601840a0005, 0x22c05601b007802e006, 0x10e831814c096047022010e006, 0x118831814c096047022010e006, 0x6f5c0a002f0100030010007, 0xdeb821808c02600b0038010007, 0x1780a404e007, 0x6f5c0a00300100038018008, 0x6bd737426412e09201c00db02c0054018008, 0x6f5c0c204f0178080018008, 0x8c026007002000c8058028008, 0x8c02600b002000c8058028008, 0x8c02600b00380100064028008, 0xcc6046013005801c0080028008, 0x8c02600b0038010006402c008, 0x6f5f591a14cc60a804901a8073836c1b00b805482380c2008, 0x66e8032009, 0x42009, 0x36c052009, 0x1b600b, 0xa603300fa065030813408800c, 0xb403a00d, 0x13405a00d, 0x4b815c06e01f00bc04c00e, 0x25c0ae03700ec05e00e, 0xbc03e00f, 0x37af98d06d818409a03a01a80bc05a00f, 0x13c05e00f, 0x1b6013, 0x2c80e4032015, 0x12a015, 0x4d80ec03801b80c804c016, 0x4d80ec03e01c00dc064016, 0x1c80dc032017, 0xfc03e017, 0x12e017, 0x36c130018, 0x6630130018, 0x492018, 0x184042019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x66e82300980308154070019, 0x3c41c20db03c80e8072019, 0x25c1240380072019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x198d06d80e803c01c, 0x337998d04f027003c01c, 0x19ba04f027003c01c, 0xcdd036c03c01c, 0x30817c09e01f, 0x3f81840be01f, 0xb003800c205702a813c09a020, 0xb0038010006102c015c09e020, 0xb0038010007f030816009e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x7082040c2021, 0xcf4036c0c2021, 0xcf466ec144022, 0x1b6023, 0x964072025, 0x5480c4052027, 0x3c81d40e807203601a00c905c02a410e028, 0x1a807403041600a90530264110028, 0xd403a01600a90530290110028, 0xd403a01700b00548298110028, 0x66ec3500f10648298148028, 0xcf4036c150028, 0x66ec150028, 0x4b2028, 0x1a9c06d82b0058029, 0xc405a029, 0x1bd7cdd036c0c2055027811005a029, 0x12400e4062029, 0x6d82b0076029, 0x3c81a40ca029, 0x960152029, 0xd0a679c15802c, 0x4ba02c, 0xcf466ec1dc0e406d82bc09c02e, 0x6d82b810e02e, 0x6b81dc0be057829811c02e, 0x68533ce1ae078833c14602e, 0xd0a679c15c02e, 0x6202f, 0x9902c8068033, 0x36819405e02e016a0b20520270130034, 0x3e41b60d505a828c132034, 0x1a40d0986d01aa0bc05c02c8148034, 0xdc9036c168034, 0xd20684c168034, 0x4ca034, 0xd20684c16c036, 0x685416c036, 0xcdd66302300db04c01600ae038, 0x5e010007903a01a00b0038, 0x172039, 0x6d830008003a, 0xd8507381b60d0063023809c03a, 0xd8508741b60d0064828809c03a, 0xd85033809c03a, 0x42007e03e01c80d403a, 0x1a9cd20830817403a, 0x7303901b603b, 0x66e81b603b, 0x17e03f, 0x7002000c105f02e0140040, 0x4081e40c2041, 0x1b9306d82040c2041, 0x18a045, 0x18e047, 0x88c1b60c6056821c09c04c, 0x3a01b60d8066021c09c04c, 0x100078839c1b60cd05802b40e004c, 0x35901cc078836c15a04c, 0xd646a6c19804c, 0x96419a04d, 0x97019a04d, 0x6b2039c0db068032410e04e, 0x353a0e806d836010e04e, 0x35900e806d836010e04e, 0xe703781a00cf065031811c04e, 0x6b2043a0e406d834014404e, 0x6b2043a0f1073836c14404e, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0x6a7419c04e, 0x1b92cdd036c1b004e, 0x1b6051, 0x35e9ac7cc603e41d00db06803240ac054, 0x35e9ac706c83240ac054, 0x1ac706b03500ac054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x3e81840ba055, 0x1b93d64e9001d00db04001940c2055, 0xd7a6b1c1ac056, 0x6b241ac056, 0x6e4f3740db030817c0ba057, 0x4081e40c2059, 0x1b2059, 0x4081e40e2061, 0xf806d82040e2061, 0x1b9306d82040e2061, 0x1bd606d82040f2061, 0x37260fe07e02040f2061, 0x6d8264100061, 0xcdd836c100061, 0x6e4c3e00ec074036c102061, 0x8083841b2061, 0x9601c2061, 0x34820fe07e03c81d40e406102e80d4064, 0xf8072036c0f0064, 0xd7a83901b6064, 0x6cd81c8064, 0x1b6407503981c806a, 0x66ec1b606b, 0x1bd607f03f01e406b, 0xdc983f81f806b, 0x1da06d, 0x3e00f1074034010206f, 0x1e108003c81e20ea07403981b00c90580288110070, 0x8003dc1e20e706c0324110070, 0x8003c41d80c905c02a4146070, 0x12c07c02000f10740334160070, 0x7c02000f107703a01a0070, 0x542070, 0xa801e2071, 0xdc983f81f8073, 0x1ea075, 0x1ee077, 0x36ca0fe07a835416a078, 0xdc983e01b6078, 0x1b9308083c41c2078, 0x1bd607f03f01f0078, 0x1bd607f03f00fc07c, 0x202081, 0xcc60248114086, 0x36c144086, 0x43a0ee074039c18c0bf05b8238110087, 0x11483c41b60d806a8324110087, 0x324112087, 0x2bc11e087, 0x33c11e087, 0x6b82dc12e087, 0xe806d835c132087, 0x4001d00e7070836c132087, 0x5b82a414e087, 0x7382a414e087, 0x7382bc14e087, 0x7382dc14e087, 0x7581ce0de06b834816e087, 0x67832418e087, 0x6b832418e087, 0x73832418e087, 0x8881d00e706a8340192087, 0x8881d00e706c0340192087, 0xd483c81e20ea06c0354192087, 0xd403a01700b505682a414c088, 0x7201d00d00648318188088, 0x3e01d00db06c0354188088, 0x11103a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x10007c83d01de0e706c0340192088, 0x3e01d00db06c035419a088, 0x1b608b, 0x14208f, 0x1b6093, 0xea03701b00d50690334192094, 0x7501e80dc06c03541a4094, 0x7581bc0d806b834818c096, 0x7b82e416e097, 0x4420db06c0354188098, 0x492098, 0x7c8364192099, 0xcdd663413c09c, 0x1b609d, 0x37c0fe06002fc16c09e, 0x1b609f, 0xf004001c20de06e03601a00a0, 0x3841820a1, 0x8841e40ea07303901840a2, 0x11483e41c80db06c03401920a2, 0x66341b60a2, 0x14a0a3, 0x14e0a3, 0x6a01f20c905c02c01520a3, 0x1660a3, 0x1ce0a3, 0x33180a3, 0x37240a3, 0x5c82d41520a5, 0x8741ec0ee074039c18c0a6, 0x4b20a8, 0x7c82e416a0a9, 0x7c83041720a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x3d80fc07683901980ac, 0x4ba0ac, 0x6082f416a0ad, 0x7883bc19e0af, 0x7883bc1ce0af, 0x1820b1, 0xa801e20b1, 0x6c816c0b3, 0x3e80fc07a83901a80b4, 0x7c83041720b5, 0x7e02000f907b03a01b00b5, 0x1b60bb, 0x8083c41c20c1, 0x1b60c3, 0x7581ec0de06c035c1a40c6, 0x7581f20e706d83601ae0c6, 0x1b60c8, 0x3c41a20c9, 0x6c835c1aa0c9, 0x1ac9cdd66304b80e006d83641aa0c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x7c83841b20c9, 0x7883a41ce0c9, 0x7c83c41d20c9, 0x1b60cb, 0x7883bc1ce0cf, 0x1b60d3, 0x1ba0db, 0x1be0db, 0xdc903981c80db, 0x1ca0db, 0xd7a83c41d20db, 0x1d60db, 0x1e00db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x33cc0db, 0x35340db, 0x6e4b5ea0db, 0x6f5b66e0db, 0x36ce0db, 0x6f5b7260db, 0xa803e010007883b81d00e1, 0x1b66d8583a81cc0e4, 0x1bd6db283f81f80f2, 0x420117, 0x420119, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x420133, 0x420137, 0x37ae14d, 0x420161, 0x37ae161, 0x420179, 0x4381a9, 0x4401a9, 0x4441a9, 0x4621a9, 0x4401af, 0x4461af, 0x4421b3, 0x4501b3, 0x4461bf, 0x4381c9, 0x4401c9, 0x4441c9, 0x4601c9, 0x4461cd, 0x4401cf, 0x4601cf, 0x4421d5, 0x43a1d7, 0x4501d7, 0x4461e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4501f5, 0x4501f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x3615af5, 0x36c9b0b, 0x359198c073836c15a04e, 0x3900e806d835418c088, 0x4a01cc0db04001940c204f, 0x1b93073836c1aa0a904001940c204f, 0x21106d82000ca061, 0x74036c1000640308158052014, 0x21106d82000c204f]
def ts : List Step := [⟨0x108836c100061,49,0x110028025405600ef02ee05d8096810502be03a00ad009e014a02880be0170011c05c809f8173018403040bd0121027204dc091813c02e204f40938138026a0240086800201ba036407f80bb0200040807a80f7024c03f402380ba⟩, ⟨0xdebebd331824806d8138074019,36,0x22005004a80ac01de05dc0bb012d020a05c00af80e802b4023804f00a5014405c80b98121027204dc091813c02e204f40938138026a043400100dd01b203d407b8126⟩, ⟨0xdebe9001b6080030815409c014,27,0x5d800880af004204f000100f501ee04f809b01380182050c0ba017e008e03f405d009001fe02ec0800102026e04d40a00170⟩, ⟨0x37afac8d0a66304900e8073836c09c014,18,0x4a80ef002205680bb00a20278049c09c0135021a000806e80ea024c036407a80f7⟩, ⟨0xd64e6eb31825c06d83641aa0c9,2,0x950129⟩, ⟨0x6f5f4800db040018409c014,41,0x18101f8045c04a8097000c056c0758177015a06000bf8170024e037409b013801d4050c0ba01370280049806c8005003a03040bf00fd012004d401980470174000807f80bb0200040807a80f7⟩, ⟨0x37ae0db040018409c014,51,0x3980428026001005800220046014200b801780df0168029804f8172011c06080998121025e048c09380dd000600080250033028c05f409b0138018203a80a1817402fc011c07e80ba012004dc09a8140024c036407f80bb0200040807a80f7⟩, ⟨0x6e4f5920db06c82000c2015,23,0x2c8058805e00be04a000c00b401500498025014e02fa02b400a000201fe02ec080010201ea03dc02380ba⟩, ⟨0x37afac906d82000c204e,73,0x73010e01b402800be00be015002d00d3011a020806880370130023807c80f8013e06100b0815b02ee02b409081320262048c054016e02780374025014e02a005f40a68136027003040ba80c601a004f809d013b01d4050c0ba017e01fa024009b81350280049806c8041001a005c009801400ae00480c1800201fe03d407b80470174040808000bb⟩, ⟨0x1bd706d82000c204e,42,0xa100bd005605ac08b80b4026005940bb00a0014a02880c28083002600340c18143026c05d00bf0137028004f40938138024c04d4048010d01b2000807f8100020403d407b80fd0066011c05d00bb⟩, ⟨0x6d82000c204e,44,0x28402f4028816b022e05d80980165003605cc096808c0116029c09f00c302ea05040a200c5030c04ec09d0139026e049c09c0126026a0240086800201fe02ec080010201ea03dc07e804a008e02e80a3017d⟩, ⟨0x6f581c20db06c80e8072019,7,0x358028012c027604e80930138⟩, ⟨0x1bd606d8364100061,32,0x15c035c055005e00ba01700c4001b027c050409d813a015004980b8813d0120000807f80bb0200040807a80f70094011c05d0146029c05f40c380b4⟩, ⟨0xe006d82000c2058,27,0x90022002f005c004802c005900be01700540003000403fc080010201ea03dc0250033008e02e805d8145028c05380be8187⟩, ⟨0x35900db06c82000c2039,50,0x3a801a0132026c0560005027c05e000380d4018001c40320050027805c409e8135000403fc080010201ea03dc07e8033008e02e80c38170011c05c80908123012002ec0a40189025404b009300bd00da033c08e016d017c062805a0138⟩, ⟨0x1ac806d8364100061,19,0x2ac043004f031604ac095018a016804980b8813d01fe02ec0800102008e02e80a3017d⟩, ⟨0x35ebac8070836c100061,62,0x80812201f601e40a101100064009408d00de00f000b00aa001002ba05680b3815e02b2055808a00ec01c803a80a08143027c05d009d81370280049c09a80dd01b2000c00100ff0200040807a80f701fa012801980470174061c0b8008e02e404840918090017606300b68115022202f80930138⟩, ⟨0xdb04001840ae038,10,0x43005301fe02ec0800102008e02e80a3017d⟩, ⟨0x35900e106d82000c2038,71,0x3006b00650084005802a000f00fa00b400c8031012a026c042011d01a4011807800f401c0049007d00e9015202c00c7016302b00370056004f027604cc098813a02e204f40b7013c024e000806e80d901fe040008100f501ee01280198047017405180a5814c02fa061c04701720242048c04800bb031801b408a8111017c049809c018d⟩, ⟨0x1ac8070836c100061,36,0x1d803240b2010302080488044804d031e045408e00cf022201b40b680be026604c809c8137024e04e0048010d01ba036407f80bb0200040807a80f7024c011c05d018c⟩, ⟨0xd2003a01b60d805682a414408702b0150072019,29,0xe70156058808280ed02a2054807700e301040210025804c00cc04cc0988139026e048c0b8813d02dc04f00938138026a03740930088⟩, ⟨0x6f5b3180e806d81e00ac054,11,0x2a409f00d6028204ec09d0171027a049c09c0126⟩, ⟨0x35900e806d82000c2039,43,0x3a80110178001805200c9001c02f601c40358191024c043406c818702de05c004701720242048c048018c00a6014802a00400314045c007007600a2064007e80470174000807f80bb0200040807a80f7⟩, ⟨0x3a41b6078,7,0x35009a012e025a049809c0135⟩, ⟨0x33180e606d81e00ac054,14,0x5480d402e804d00a18137028005c409e81270270049809a8194⟩, ⟨0xd64036c100061,68,0xfa004c021802d01080474069004601b60244088002500f2039408d00de00f000b00ab801002b4056c0af015601e403b00750195032606480ca005400a4014c0c50190031805c004701720242048c0b7013c024e04e004800dd01b20498001800201fe040008100f501ee03f40250033008e02e805d8146029605300be8187⟩, ⟨0xf906d82000c2059,27,0x4940b180b1020c014c05a01270270043402380ba01d4050c0ba0173032c04dc09a8140024c036407f80bb0200040807a80f7⟩, ⟨0x6d82000f0061,44,0x23c048007980ca019a05a40b4016702f2033c08300ec022205b406a812c017c06280cb80d40274049c08680dd01b203fc05d8100020403d407b8126030e04f809b01380182050c0ba0173032c04dc09a8140⟩, ⟨0x36c100061,26,0x568179009e044402800be031401500cc0143018204f80ba0173032c061c0a3017d008e02e804800bb026e050009c0135⟩, ⟨0xe106d81e40c204f,44,0x1bc009403c015a005805dc023000d015800c4018001f01c8013801a8047022201b403000e2017c05c409e80d8016604f80a380b8020e04b409c00ea026804d406e81260006000406d010e0172066409d813a⟩, ⟨0x4460db03c818409e008,40,0xea003804d002c001204f0000815e00c205bc0b8008e007600f80640078023403340b3812d024e049806c00b5026804d409c00da021c052805c0121024605c80b9813e0172066409d813a⟩, ⟨0x1b60d505481e40c204f,50,0x338048006a00cc0cd806202de05c00470089007600f803c011a02a80334064015d02ce05dc07581210246018c09380d80126052805c0107025a03a808e00ce016a04e006e812602e405cc09f00e401b4043809a00b9033204ec09d0135⟩, ⟨0x1b6079030815409e009,37,0x990136016c058011701c205a8024004900da002c01a803402e204f406c014f0170041c0b9813e025a04d009a81260238033805a81380002036808700b9033204ec09d019a⟩, ⟨0x37afb9215006a01b60a902a8110050008,19,0x280408076021e05b0034006900da04b408e01380002037409300e401b4043809a0135⟩, ⟨0xdb05481e40c204f,47,0x5bc031017000e0023803700720132027003a019e012a03bc078815302b8066c0ce80ac03380484091806302e204f409380d8017004b40750134026a047006700b50270037406d010e024c05c80b9813e0172066409d813a⟩, ⟨0x1b6079030815409e029,49,0x1e017e02380b8016f00c403100380121027204dc0918063029202e0000817202e604f803b009901e2036008e011702d804440cf80ce016a0254077815c0336067406e812d024e04e00750134026a049806d010e0172066409d813a⟩, ⟨0xd4e036c150028,8,0x11c05c0048016f00d801ac0908123⟩, ⟨0x6d81e40c204f,24,0x1d602b00cd81a0006a06840cf8171027a049c06d010e025a04d009a8126027005c80b9813e0172066409d813a⟩, ⟨0x36c0f2061,22,0x66813002ca029405181a2025a05cc09a013e021c02d405c813b027404f40938138024c04d406c0199⟩, ⟨0x1ac8073836c0c204e,24,0x1fa03f80b580b6019e045c06681760140059408380da0260028c08601270270049806c01990328068c052813d⟩, ⟨0x1ac8073036c14404e,11,0x57c04f010501b404e409b8123024e04e00930135⟩, ⟨0x3500f906483041520a3,3,0x428089811b⟩, ⟨0x1af4110036c0c204e,70,0x7e807f0148008c0410083000000f4013802a0072026c03b00cc02d804440d300c7023201f001a80bc019a01e8035016602aa05480318036015000fc0b7013c024e04e009300d80328029409e80d4034605340a080ce016e046c044809402680664030816f02e0023804781350242048c0b90108021203fc08681a5034805cc0800102⟩, ⟨0x37afaf4cc6875036819407c836c1820b205682900c204d01d00bc05a029,36,0x4000100560015010001f808c011f003801540410000007800f4013810000c600d801f8171027a05b809e002a007200d4054006f00c205bc0b8008e0242048c0b90173⟩, ⟨0x34299bb06d833c09c02e,7,0x46403b807b027804e009a816f⟩, ⟨0x1bd7d7a07b03a81b40ca03e41b60c105181c00c204d01d00bc05a029,35,0x32c08901160222020804e816c007a045c01501a8007204e8054012602dc04f009c013501b00664067006102de05c00470121024605c80b981080216043403e0035⟩, ⟨0xdebec2b37998d0e707002000db05c02b810c06e027010007402f01680a404000e,27,0x22804b00f6005002480228091007400a402b00000070003801501020200018c01b00a8007e049c09c01260294022403e0035⟩]
def os : List (Nat × Nat) := [(381,0x108836c100061), (382,0xdebebd331824806d8138074019), (383,0xdebe9001b6080030815409c014), (384,0x37afac8d0a66304900e8073836c09c014), (385,0xd64e6eb31825c06d83641aa0c9), (386,0x6f5f4800db040018409c014), (387,0x37ae0db040018409c014), (388,0x6e4f5920db06c82000c2015), (389,0x37afac906d82000c204e), (390,0x1bd706d82000c204e), (391,0x6d82000c204e), (392,0x6f581c20db06c80e8072019), (393,0x1bd606d8364100061), (394,0xe006d82000c2058), (395,0x35900db06c82000c2039), (396,0x1ac806d8364100061), (397,0x35ebac8070836c100061), (398,0xdb04001840ae038), (399,0x35900e106d82000c2038), (400,0x1ac8070836c100061), (401,0xd2003a01b60d805682a414408702b0150072019), (402,0x6f5b3180e806d81e00ac054), (403,0x35900e806d82000c2039), (404,0x3a41b6078), (405,0x33180e606d81e00ac054), (406,0xd64036c100061), (407,0xf906d82000c2059), (408,0x6d82000f0061), (409,0x36c100061), (410,0xe106d81e40c204f), (411,0x4460db03c818409e008), (412,0x1b60d505481e40c204f), (413,0x1b6079030815409e009), (414,0x37afb9215006a01b60a902a8110050008), (415,0xdb05481e40c204f), (416,0x1b6079030815409e029), (417,0xd4e036c150028), (418,0x6d81e40c204f), (419,0x36c0f2061), (420,0x1ac8073836c0c204e), (421,0x1ac8073036c14404e), (422,0x3500f906483041520a3), (423,0x1af4110036c0c204e), (424,0x37afaf4cc6875036819407c836c1820b205682900c204d01d00bc05a029), (425,0x34299bb06d833c09c02e), (426,0x1bd7d7a07b03a81b40ca03e41b60c105181c00c204d01d00bc05a029), (427,0xdebec2b37998d0e707002000db05c02b810c06e027010007402f01680a404000e)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 381 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1bb0d406943391918c6c6002ef1708ac450427c13c89b846222e114088c44421a109883c3c41b20d5866832a17e0b785502a615009e04401f00ee07202e412e096049824411e08a044021c10c07c03c01d40e406a03081780b0054028013c09604301d80dc06c003 else (if page<2 then 0x462a2f910c83641920b90528174021eacf4c76d3aa1ccce186fe37b9bd4de86ef3771ba8dae6d43681b2cce064f30497e0bc05dd2db16d4b5e5ae2d41604af65142889440a144f027693ac9a84cc26492c095a4ab254927090e47f23f101c7e43ea1ed8f547a23ac else 0x6a2b491a3ed13688b441a1ed0e684b421a06c9464631dd8e2c70633b1958bcc5d62b31558a4c445f72fb17d6be55f22f8d7b0bcb5e52f1574aba45c2add1672b24591ab7d582a70535294d4529ee4f626252f896c4b5a5a92c495b49b24c120a90446a23451a08cd)) else (if page<4 then 0x85242720db06782840c5ff4ff77f3bf15f04f4f7a73d2de8ef457a1bcc9e10f057813bf1df6efa77b3bc1ddeeed775bb85dc0eda767bb2dd6ceb07563a71d06e717313975caee56728b929c8ae3e717b871c22df16f0b75dba6dc66dfb6cdb62dad6cc3535a92d48 else (if page<5 then 0x9a3cd166893439a0cd0267f33e99eccf267733a99ccce261d2fa96fcb625ad2d1967cb365992cb9654b0a5492a3939495a4551ef8f3c7763ad1cf8e6c71e38b1a88d2c68a32318a8c1c5e22e115189b447a235117889c43a21910b88544222030f187443861930c3 else 0x15c3ae156c2b4959eace5662b1f58cac5d62ab13587ac2d612acb563aaf5576aa9548aa0d502a7f529a89543ea15502a7f53e69e14eda7653ae9ab4baa5c52ce9654a4a50d28293f477a2651268313dc9e7cf2e7893b79d24e867373879accd4a693348))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5525 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5525 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5525 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5525 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 54, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 374) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg374 : ∀ k : Fin 7, 5525 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 5572 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (374+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 381) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5572 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5525) := by
  have h := origin1Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5572) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-5525) := by
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5572, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs374 : i < 374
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
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2]
  by_cases h : i<5572
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5572 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5572) hj
    change Sat f (wantedMask (i-5572))
    rw [q]
    exact outGood f good _ hj
