import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0x10e004, 0xcc60248114004, 0xe005, 0x6f5c0ca04d0120050010005, 0x1bd7cdd036c09e03000c8054010005, 0x37afa40d0983e41800b905482600820380168064010005, 0x64012005, 0x13005802200e004802000c8050018005, 0x37af9ba06d813c0880300120064018005, 0x9401a005, 0xb401a005, 0x13401a005, 0x37ae04401680a4028005, 0x1a806402a005, 0x2a806402a005, 0x1a400ea03e41b60d806a806402a005, 0x11402a005, 0x6f5c0ca05501680a4032005, 0x6d9b671b0b09402a00f206a01680a4032005, 0x1680a404a005, 0x3280a404a005, 0x3280b404a005, 0x11404a005, 0x4a015006701c00b4052005, 0x6f5f3760a803280ec070005, 0x2a813408a005, 0x32813408a005, 0x32815408a005, 0x1ac8074036c1b00c6056819408a005, 0x35e9a9b06a033008a005, 0x6302e01600a9053029012c08e044021c050006, 0x10e831814c096047022010e006, 0xdebe6f331a0db0180064018007, 0x3380a404e007, 0x8540a00300100038018008, 0x6f5c0a00300100038018008, 0x10604a80d8050027810405a0240100074018008, 0x8c026007002000c8058028008, 0x4a015006801c00a4048008, 0x9402a00f206502080a4048008, 0x9402a00d003801800a404c008, 0x66e8032009, 0x36c052009, 0x43203a00f007002400a, 0x1b600b, 0x6f5c1b602d014808001c00c, 0x5680f405a00d, 0x13405a00d, 0xfc03e00f, 0x6f5839c0f106d828803e00f, 0x11e00f, 0x1b6013, 0xcdd663023009802b80e0040014, 0x4c80e4032015, 0x12e017, 0xcc03601700a004c8250110018, 0x36c130018, 0x492018, 0x8c02600f205501a80a4040019, 0x19bccc6836c042019, 0xcdd036c042019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x5e0100079034015406a019, 0x3c41c20db03c80e8072019, 0x3c8104072019, 0x2800c00400104076019, 0x9602800790388104078019, 0x3c81640ae019, 0x6c826412e019, 0x5c8284132019, 0x6c82e4132019, 0x920132019, 0x198d06d80e803c01c, 0x19ba04f027003c01c, 0x4900c0030010407a01d, 0x3f810407e01f, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x142021, 0xcf466ec144022, 0x1b6023, 0x1bd7dc989601b608003c81d00d006502c015c088024, 0x8440e806c0340194088024, 0x3280b4052025, 0x14a025, 0x6a01e20db051826405a028, 0x3981c80db0540288074028, 0x2000e806082d415a0a90500220080028, 0x3c81d40e807203601a00c905c02a410e028, 0x66ec3500f10648298148028, 0xcf4036c150028, 0x66ec150028, 0x4b2028, 0x1a9c06d82b0058029, 0xc405a029, 0x1c4062029, 0x34800f1070836c1b007903000e8072029, 0x25c03c8180072029, 0x331825c04c0180072029, 0x708284076029, 0x3c81a40ca029, 0x36cc0a303881a80d2029, 0x36cc0a303c81a80d2029, 0x960152029, 0x2d807c03801b409802c, 0xd603b01780b005682a814802c, 0xd0a679c15802c, 0x4ba02c, 0x2080f406a02d, 0x37279bccc685001b60c004000e807002d, 0x1b93cde66342800fe07e030013c09c040010407002d, 0x4b8140078836c1920c0054828c07002d, 0x3e810407a02d, 0x36819409a02d, 0x7682b411a02d, 0x97015a02d, 0xa804c8258124033819802e, 0x7782bc11e02f, 0x82031, 0x4040e2031, 0xd20684c168034, 0x6854168034, 0x4ca034, 0xd20684c16c036, 0x685416c036, 0x3f810407e037, 0x1b9306d82000f206803281600ae038, 0xcdd66302300db04c01e40ae038, 0x5e010007903a01a00b0038, 0x19bb12e02a0082039, 0x172039, 0x6d830008003a, 0x19bb070036c0c003a, 0x43007e03e01c80d403a, 0x690414603a, 0x1a9cd20830817403a, 0xcdd830008003b, 0x70036c0c003b, 0x36c0c803b, 0x36c10c03b, 0x7303901b603b, 0x66341b603b, 0x66e81b603b, 0xdeb03f81f803b, 0x35ea03b, 0x17a03d, 0x1b93070836c1b00d005e02e00f0040, 0x7002000c105f02e0140040, 0x2000e106f03701b00d006082f0170040, 0x37260fe07e02040f2041, 0x974182041, 0x18a045, 0x6bd01d00db06c02b40a804c, 0x353a1cc078836c15a04c, 0x35901cc078836c15a04c, 0xd646a6c19804c, 0x92419a04d, 0x97019a04d, 0x6b2039c0db068032410e04e, 0x353a0e806d836010e04e, 0x1b92cdd036c1b004e, 0x1b6051, 0x35e9ac706c83240ac054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x1b2059, 0xe4070036c0c8060, 0xdb307801d40e607203781b80d806802800d4060, 0x6d981d40e607203800d4060, 0x4001e20ec07403841b60d806802c00e0060, 0xf907883901c20db0648288132060, 0x7801b60d8068028c132060, 0x4001f20f407403841b80d806802e0140060, 0xf003841bc0dc06c0340140060, 0xdb30380146060, 0x26412e0920180060, 0x7802000e106f03701b0060, 0xdb203801b6060, 0x6bd41c0060, 0x6cd81c0060, 0x1b6605181a80cc064, 0x6f581fc0fc07903a80cc064, 0x34820fe07e03c81d40e406102e80d4064, 0xf8072036c0f0064, 0xd7a83901b6064, 0x6cd81c8064, 0xce065, 0x3c81c40d2065, 0xd6065, 0xe6065, 0x36cdb3707503980d4066, 0x1ce067, 0x1d2069, 0x1b6407503981c806a, 0xdb36ce41d406a, 0x7303901b606b, 0x66ec1b606b, 0x1bd607f03f01e406b, 0xdc983f81f806b, 0x2040fa06d, 0x12c07c02000f10740334160070, 0x7883b01d00e106d8360182070, 0x7c02000f107603a01a0070, 0x542070, 0x37260fe07e03e0102071, 0x7883b41d2071, 0xa801e2071, 0xdc96d941e4072, 0xdb287501b60d806a82d4132078, 0xcdd83e01b6078, 0xdc983e01b6078, 0x1b9308083c41c2078, 0x36ca0fe07e03e01e4078, 0x1bd607f03f01f0078, 0x1f2079, 0xde06e4c1f807c, 0x6f041fc07e, 0x6e4c3e00fe07e03e01e20ec0740340160081, 0x202081, 0xcc60248114086, 0x43a0ce057027811e086, 0x36c144086, 0x324112087, 0xe806d835c132087, 0x146087, 0x7382a414e087, 0x73832418e087, 0x8881d00e706c0340192087, 0x8a41a00b00500238118088, 0x8c41a00b00500238118088, 0xcc03601700a004c8258128088, 0x6a01d00b805802a4146088, 0xd403a01700b00548298148088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x3e01d00db06c0354188088, 0x7201d00d8068032418c088, 0x324132089, 0x324152089, 0x970192089, 0x1b608b, 0xd603b01780b005682a814808c, 0x33415a08d, 0x14208f, 0x77833c18e08f, 0x1b6093, 0x7501e80dc06c03541a4094, 0x19405a0270130095, 0x19406a02d0138095, 0x7a82f416a095, 0x7a835418a095, 0x7b82fc16e097, 0x492098, 0x384142099, 0x6082e4152099, 0x7c82e4152099, 0x6c8354192099, 0x6c835c192099, 0x708364192099, 0x7c8364192099, 0xcdd663413c09c, 0x1b609d, 0x1b609f, 0x3841820a1, 0x9241b20a1, 0x8741e40ea07303901840a2, 0x8841e40ea07303901840a2, 0x7841f20db06c03541a00a2, 0x66341b60a2, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1ce0a3, 0x33180a3, 0xdeb68ff3d00a3, 0x35ea0a3, 0x37240a3, 0x4b20a8, 0x3c41620a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x3d80fc07683901980ac, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7883b419a0ad, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0x7e02000f907b03a01b00b5, 0x1b60bb, 0x4b01e007883841b60c1, 0x8083c41c20c1, 0x1b60c3, 0x1c407203501980c5, 0x1b60c8, 0x3c41a20c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x7c83841b20c9, 0x7883a41ce0c9, 0x1b60d3, 0x1ba0db, 0x1be0db, 0xdc903981c80db, 0x1ca0db, 0xd7a83c41d20db, 0x1d60db, 0x1e00db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x6f5b3760db, 0x33cc0db, 0x35340db, 0x6e4b5ea0db, 0x6f5b66e0db, 0x36ce0db, 0x6f5b7260db, 0xa803e010007883b81d00e1, 0x8083e41e20e1, 0x1b66d8583a81cc0e4, 0x1bd6db283f81f80f2, 0x420119, 0x42a119, 0x37ae119, 0x408129, 0x41a129, 0x428129, 0x37ae129, 0x40a12b, 0x37ae141, 0x42216d, 0x428179, 0x37ae179, 0x442195, 0x462199, 0x4521a9, 0x4421ad, 0x4621c1, 0x4421c5, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4381cd, 0x4421cd, 0x4461cd, 0x4461cf, 0x4421d5, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4421ed, 0x4521f1, 0x4421f5, 0x4581f9, 0x9704b0248, 0xa844b8248, 0xa844ba249, 0xa804b8258, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x37ada41, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x3615af5, 0x12807483981b60a201d0090032008, 0x1a40cdd09644220e706d82b4152098032813c09a020, 0xdebebd331824806d8138074019, 0xd64e6eb31825c06d83641aa0c9, 0x3a41b6078, 0xd4e036c150028, 0x3500f906483041520a3, 0x6bd01d00db06c02600a804c, 0x1b6061, 0x6a733760db06a8288110029, 0x1ac8cc6036c15a04e, 0x6b201b60ad055029009802c, 0x663444614006d8360058029, 0x1bd7cc683a01b60cf0660154058029, 0x331a0db01a80a404e025, 0x37af98d074036c19c0cc05800e0058029, 0x6f5f5380e806d8110058029, 0x6bd41b6078, 0x37afa9d12e03a01b6029]
def ts : List Step := [⟨0x3593a9c12e03a01b6045,24,0x1e4060802a00a902ee00700bc800101ba023008980e4032002fc04a811a02fa04a80968055027203d8097809c⟩, ⟨0xd7aeb201d00db056822010e045,17,0x15f02c603c004f80e90036052405f817e02760514098013c025e04e404e0001⟩, ⟨0x35e9a9c08c03a01b60ad05102200f206502280e0052005,12,0x108029c0838188013a02a000d801c025e05ec0a10113⟩, ⟨0x39a0e806d8310110087,14,0x7800e902bc04400b10161027a04ec0968130027804bc09c80e7⟩, ⟨0xd646a702300e806d82b411008703c8114070029,19,0x4c407900a80034027c0ca80ad0328064c00080e7025e05ec0a1013c0272061c04e00dd⟩, ⟨0x37ae0e806d81e4058029,33,0x13101e402a00c6018e0144062805a811a022c045007100e4032c019806e80fc01ee05140bd8142030e03d8097814d0248018809e009c0324063c0c88070⟩, ⟨0xa003a01b60c404301e0058029,18,0xaf80f1031604cc06c80b50236038807200fc01ee0514098013c030e03d8038012f⟩, ⟨0x1bd7074036c058029,35,0x2dc08901480266007805f00ad0144001004f80170022065400080e7033006400cb81920138063c0310191026e04d80a10130027804e40c380f600e004bc0158153⟩, ⟨0xdeb836c058029,59,0x220092804700fa02580c6806e02300458088815a02ce02b801481090208019006a012400b2040c01d00d201180188013817002e605f0033011c02fa02bc06500910306048409d0134018e06640a98151026e04a809b013d027605140968176028204c009e012f0272061c038002b⟩, ⟨0x1ac8d2066e84b80e7070836c1b00ad0438194070008,42,0x13003702960080007018001d001fc08e00b602e000e4081810401f4014c09600b4016e027c0ae816802c603cc0750137026c04c00c380f6026804f00c480e9025e000c001010b0218043407b80fc⟩, ⟨0x6d81e4058029,64,0x19c0214036815500ae0550006014c0296002006a80350154003c00e003d02e202ac0540039020604c809881090158066c0348066025e05ec0a1013c00e000ac06400cc027602e00a5013e027e04f40c3806f02f205e80a080e4023605f40a18146002a000808581400218043407b80fc018005100cd0139⟩, ⟨0x36c058029,36,0x336019c09980b101b806700be80e400de042c0600143023602e00640179028005100a3014a019805e80cd002b021a04fc086013e027a04ec0a0812f027804e40c38070⟩, ⟨0xd4036c10c028,12,0xbc042c08a811401c4039008680fc01ee0430097813c⟩, ⟨0x1e106d8360152028,15,0x44407480e7033c04800ac816002d2059c09e813b025a04bc09e0139⟩, ⟨0x6d83600f002c,31,0x2e005a00db0094041802e80e40164067c09f8137026c04f809e813b026004f00978139030e00e8081817000c201c00c1818402f805f40c8019d⟩, ⟨0x36c0f002c,15,0x36c05c010a0212068009f813e027a04bc0c3810302e001840ce8070⟩, ⟨0x36c1b202c,82,0x12007c00660170044006f003e01f40050059008a05e4074011d00860158041808c030803a409a001c0006034c0ab017c018a0004055003d005403580a5017d0184031006180c101c802a00558089017402e005c808e015a02d40838049021e04200258109015804fc095013e027a04ec0a2812d014c05ec0a10176028204f009c818701ec04bc06901730074040c0b80061033a01c006e81a1⟩, ⟨0x3801b602c,46,0x418048010e02ac02e80e6030804d0069817c018a03580be80c20188030c06080e4017402e005c80ad016a04fc09f013d027605140bd8142026004f00978139030e03480b9803a020605c0030819d00e003740d081a2⟩, ⟨0x1b602c,30,0x75013a00b605f4073809302f80678030018402b2067c0b40169016804100d181a2020605c0030819d00e004dc09b0130027804bc09c8187⟩, ⟨0x8884421a806d8360132028,13,0xea026804440cf005a027a04ec0968130027804bc09c81a4⟩, ⟨0xf0836c1b0087,13,0xea02680444073813d027604b4098013c025e04e40b38168⟩, ⟨0x1b60a805181a0070029,20,0x44000005d801400b000a4013814500aa00b401a002b00c606900650117027205440a3011b⟩, ⟨0x12e03a01c20db06c02a0132019,61,0xed0204040004c01290166020004b808801b20368020008600cc021c0d3807d007c01a80690173028a05d80a081a401e8056c0ac016b02de05a80d2815902d205a00b3808b0120042c07100f701f8043008680ca022e04e40a88146023603900d300b40208061c09b8136026004f0097811c⟩, ⟨0x9241d00e106d8360150099,70,0x44007301c0034001b001000ee00340758000006604b8010802e014200c006a809f024805c809181a8007800e8086813f021804f802a802d006804e40b2815c02c405b403181a502b205a00b381a401c403dc07e017d0234054c0a3011b02ea05dc0bc808b01c802400d3009c01e203d00b00169016804100c38137026c04c009e012f⟩, ⟨0x3a01c20db06c02a0132069,54,0x3c807a0250038c07d80d701d804b803b80cf01a2051c06d00d200d601a80868145034805980b5816502b805b40d2815902d0059c08d80c80194045c07201a6027204ec07880f301e805800b480b40208061c09b8136026004bc092012302e006a408e013c⟩, ⟨0x1d00e106d8360150099,51,0x3e008000f9024c03fc09701010166036406d003800ca021c0d381aa0248048c0b8004c03520470086013902ae05680ae015802d606940ac816802ce045008b011b0116039004801a601e203d00b00169016804100c38137026c04c009e012f⟩, ⟨0xe8070836c1b0099,40,0x13401c804400d8020a041804380ee023a06ac09f813e034803d00ac81690216038807b80fc021804340a98146023605d40bb81790116039004801a6016804100c38137026c04c009e012f⟩, ⟨0x70836c1b0099,23,0x1940d381830242031c0d6008b01c802400d301a502b205a00b481670168041009b8136026004f00978187⟩, ⟨0xe9070836c072019,7,0x1100488183026804bc09e0139⟩, ⟨0x1c20db05401e4072019,5,0x6001260108022013c⟩, ⟨0xe106d8360076029,10,0x5a01a600d0024009b8136026004f00978187⟩, ⟨0xe106d8360150039,30,0x4c812c024a01f4044008c0360010401f818402f805f40c801af010e04dc0950136025a05d80a08130027804bc01c812302e0047008181ad⟩, ⟨0x4041c20db06c02b40f0029,32,0x1a001400e800201d2039008580a50270046c05f00dc01b003680a4010d027e03f007b810c027c04bc09e0139007206b401580630348060c0be8190⟩, ⟨0x69001c20db06c02a00f0029,56,0x2002a000200120176006000a00000042054406c80ca0060046408d8117013e0388072016202ca06980b380b7036405f40c800fc026e03dc09b014500aa00b401a017b028405e00bb0141027804e40c38039024605c008e0103035a06c40158063034805d40bb8179⟩, ⟨0x1b60a805181e4070029,6,0x3580ca034e045c0a28139⟩, ⟨0x35380e606d82b414409803c80e8070029,33,0x9032c05fc0c0814d02a205f40a3017e0270052409d81450272040c01c802b00c6044c02a017702f20230095012d00aa039409780140016000407201a4⟩, ⟨0x1bd7d646a733740e806d82b410e07902780e0052019,10,0xcb0009029a018c072812f0028002c00081a4⟩, ⟨0x6b235399ba0e707301d00db05682a00f206602080e0052019,33,0x4e006400940118152029e05400a70076005002f00db00a3013e043409f810c027c04f409d80a6026004f0097802b00c600f400a000b000203900da01a4⟩, ⟨0x6a701c20db06c02a0074029,41,0x1510050051805f814302fa06dc0b1816401d404d006301b5011004ac00a01a60002015007201b4036605dc0bc808c025404b402a8130027804bc09c81a40072048c0b8011c020606b40d8802b⟩, ⟨0x1c20db06c02a0074029,21,0x130192054400080cd028c03900c80143023405f80be817c037004fc09f013b028a069001c81ad⟩, ⟨0xe106d836015003a,43,0x14002007b013c02200b1812b01d4029000b01a600b605e805f813a0004038808c017902fa00a8085817702f8018002f81840372043407e00f7021804c009e012f0272069001c812302e0047008181ad⟩, ⟨0x70836c1b00a8,12,0x40064049808f012402500dd01b1027e03f007b813e⟩, ⟨0x140070836c1b003b,16,0x8c0234070812b016e01840d301b00126024009b81360278061c01c81ad⟩, ⟨0x6f5f3760e106d836010e028,63,0x2080450081018800b008f00bd006201f80bc802402ee001c02a005d0002039c09f812a027c04f409d812d00aa00b4053003402720484065807b00a4013c038802f024605c0081807500a2011006c0148007206b407080b700a602d00c38137026c04c009780880256067c0dd813c00c206f00a981a4⟩, ⟨0x37af9bb070836c1b0028,40,0x1be014006f004d0236038807201bd00ea013c02900510088036004400530290038409580b4016e067c030813f01f804dc07b8136027c04c009e012f030e06900818039035a06ec0de0153⟩, ⟨0x34819bb0bc03841b60d8060828c082029,47,0x10c04d006b00fa061806c011f01440614077812202b205b00b48167016801e0068010e013604fc09b8136027c05140bb0141026004e40c381a4007206b409080f5025e047406580d502e801b00dd813c0228045408d011b⟩, ⟨0x6f5f3760e106d836010c041,64,0x84003003001de02800ac812602d2036005800b701340384091807300e806fc020810d027e04dc0860136027c050802a802d006805d80a08130030e00e40d6812101ea04bc08e81560056018c0d200d502e801b00df01bb0278038807b80fc0228045408d817d023405d40bb8179011603900de0153⟩, ⟨0x37af9bb070836c1b0086,56,0x15003f401d812700fa03f806c011f030a03bc0ac816e02ae05940b481670168043804401c0007805d40bb81790116046808a811401c4039007e013701ee043009b0135027c05ec0a10176028204c009c8187007206b409080f5025e04740dd813c029a06f00a981be⟩]
def os : List (Nat × Nat) := [(402,0x3593a9c12e03a01b6045), (403,0xd7aeb201d00db056822010e045), (404,0x35e9a9c08c03a01b60ad05102200f206502280e0052005), (405,0x39a0e806d8310110087), (406,0xd646a702300e806d82b411008703c8114070029), (407,0x37ae0e806d81e4058029), (408,0xa003a01b60c404301e0058029), (409,0x1bd7074036c058029), (410,0xdeb836c058029), (411,0x1ac8d2066e84b80e7070836c1b00ad0438194070008), (412,0x6d81e4058029), (413,0x36c058029), (414,0xd4036c10c028), (415,0x1e106d8360152028), (416,0x6d83600f002c), (417,0x36c0f002c), (418,0x36c1b202c), (419,0x3801b602c), (420,0x1b602c), (421,0x8884421a806d8360132028), (422,0xf0836c1b0087), (423,0x1b60a805181a0070029), (424,0x12e03a01c20db06c02a0132019), (425,0x9241d00e106d8360150099), (426,0x3a01c20db06c02a0132069), (427,0x1d00e106d8360150099), (428,0xe8070836c1b0099), (429,0x70836c1b0099), (430,0xe9070836c072019), (431,0x1c20db05401e4072019), (432,0xe106d8360076029), (433,0xe106d8360150039), (434,0x4041c20db06c02b40f0029), (435,0x69001c20db06c02a00f0029), (436,0x1b60a805181e4070029), (437,0x35380e606d82b414409803c80e8070029), (438,0x1bd7d646a733740e806d82b410e07902780e0052019), (439,0x6b235399ba0e707301d00db05682a00f206602080e0052019), (440,0x6a701c20db06c02a0074029), (441,0x1c20db06c02a0074029), (442,0xe106d836015003a), (443,0x70836c1b00a8), (444,0x140070836c1b003b), (445,0x6f5f3760e106d836010e028), (446,0x37af9bb070836c1b0028), (447,0x34819bb0bc03841b60d8060828c082029), (448,0x6f5f3760e106d836010c041), (449,0x37af9bb070836c1b0086)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 402 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x254929c93e49e248121c8fc4602038eb470e3761b38cf467430017f8adc56229a14109e448c242120888842820f106879037c1950c485602a81530a8854027010e07b83cc1e20ee05d02e412608c045022010807803a81d00d406703081480a004b01d80dc06c003 else (if page<2 then 0x46a23491a288243da12d06a7f53f41f58f967c43df9ef4f707ab3d31e7cf1476d3ac9d60ea87313941c9ce4270e37b9bd4de86ef3771ba8d966b23541a7ccac6373149894c125f82f11678b3857629c9444a145092841418a0a4ee26c936099a4cc26092c095a4ab else 0x6a4b521a8ad42694b4019fccfb67d33d59e0ce966f334199ecbe65d32e5962c9463831a58bcc5d62ab1117dcbca5e2ae95746b855ba2dcd65eac1549aa054bca5351da85d4009fc4f727b53d89ce4d6269532c9894c3a5f92da9624ada53526c931497a43920a904)) else (if page<5 then (if page<4 then 0x805c001ff4fe77e83f15f44f8b7c13db1ec0f5b7a5bd15e88f437973cb1e42f13788bc15df8eed773bb81d6ce9c744ba0dce2e70735b991cc0e5d72d395dcace55727b8d1c5ee2970fb871c1ee026f8b6f5b66db16d6b6b1b34d986c835f5ac8d596a9b541a9cd4d else 0x9a0cd0267f33e99eccf267733a99ccce261d2d6968cb3e59b2ca9614a4a4e525692ac8aa3df1e08efc6ce3511a68d2c68a32318a8bbc5da2e917088f447223711a88bc44221910b885442620310087cc3c61c30c3852427213709a84cc20e103076836c14603d019) else (if page<6 then 0xaced632b1758aac4d622b0f586ac2d612b07565ab1d582abd55daaad51aa85534a9654aea55529a94549ea154ffa7cd3e29ef4eea76d3b29d74e0a6f52b2945492a4151ea8f14569fc4ee276f3b59d9cec67493a29d0ce1e6b33549a94d266913479a2cd12687342 else 0x2cbd65bb2cd962cad647b23590ec7f63db145842bdb5e8aedd722b8b5ad))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 63, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 383) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg383 : ∀ k : Fin 2, 5525 ≤ seedRef (383+k.val) ∧ seedRef (383+k.val) < 5572 ∧ seedMask (383+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (383+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 383 ≤ i) (hi : i < 385) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5572 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5525) := by
  have h := origin1Pg383 ⟨i-383,by omega⟩
  rw [show 383+(i-383)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5572) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-5525) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg385 : ∀ k : Fin 5, 5572 ≤ seedRef (385+k.val) ∧ seedRef (385+k.val) < 5619 ∧ seedMask (385+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (385+k.val)-5572) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 385 ≤ i) (hi : i < 390) : 5572 ≤ seedRef (i) ∧ seedRef (i) < 5619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5572) := by
  have h := origin2Pg385 ⟨i-385,by omega⟩
  rw [show 385+(i-385)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5572 ≤ i) (hi : i < 5619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-5572) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5572+(i-5572)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-5572) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg390 : ∀ k : Fin 1, 5619 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 5668 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (390+k.val)-5619) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 391) : 5619 ≤ seedRef (i) ∧ seedRef (i) < 5668 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5619) := by
  have h := origin3Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5619 ≤ i) (hi : i < 5668) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5619) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5619+(i-5619)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5619) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg391 : ∀ k : Fin 11, 5668 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 5727 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (391+k.val)-5668) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 402) : 5668 ≤ seedRef (i) ∧ seedRef (i) < 5727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5668) := by
  have h := origin4Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5668 ≤ i) (hi : i < 5727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-5668) := by
  simpa only [show 5668+(i-5668)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-5668) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5727, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs385 : i < 385
  · by_cases hs383 : i < 383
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
  · by_cases hs390 : i < 390
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs391 : i < 391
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
theorem osLen : os.length = 48 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 48, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<48) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<48) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5]
  by_cases h : i<5727
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5727 < 48 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5727) hj
    change Sat f (wantedMask (i-5727))
    rw [q]
    exact outGood f good _ hj
