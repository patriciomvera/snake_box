import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0x10e004, 0xe005, 0x83408802400a0030010005, 0xdeb89200ca05500c8030010005, 0xdeb813c09a030010007c010005, 0x6f5c09e04d0178080010005, 0x64012005, 0xb401a005, 0x37ae04401680a4028005, 0x1a806402a005, 0x2a806402a005, 0x1a400ea03e41b60d806a806402a005, 0x37ae08103e8074032005, 0x6f5c0ca05501680a4032005, 0x342a0b401d80a4032005, 0x37ae06502680d4032005, 0x6f5c0c204d01a80b403a005, 0x6f5c0c204f01680a403e005, 0x198c12e04601c009802c0100040005, 0x1a80a404a005, 0x124019404a005, 0x4b00ca04d01d80b4052005, 0x19e905600ec052005, 0xd0a679c2580ac03600f0052005, 0x66ec2500a8034019406e005, 0x66302300980308154070005, 0x69041b60b50548294076005, 0x1a1507c82e4076005, 0x32815408a005, 0x111031814c096047022010e006, 0x64012007, 0xdebe6f331a0db0180064018007, 0xbc01e007, 0xf806402e007, 0x34800f9074036c1520a3014006402e007, 0x1b806402e007, 0x6f5c0a00300100038018008, 0x6f5c0c204f0178080018008, 0x8c016007002000c8058028008, 0x8c02600b002000c8058028008, 0x8c02600ae0380100064028008, 0x8c02600b00380100064028008, 0xcc6046013005701c0080028008, 0xcc6046013005801c0080028008, 0x8c02600b0038010006402c008, 0x34299ba108836c15806502a813c040008, 0x9402a00700300148098048008, 0x1a009, 0x36c052009, 0x1b600b, 0x6f5c10207d010007402800c, 0xa603300d805c028013408800c, 0x13405a00d, 0x6f5c10207f010007c02c00e, 0xbc03e00f, 0x13c03e00f, 0x37af98d06d818409a03a01a80bc05a00f, 0x1b6013, 0x37ae07d03080b403a014, 0x2a8074032015, 0x1c80d4032015, 0x12a015, 0x1b807c032017, 0x2b807c032017, 0x1c80dc032017, 0x12e017, 0xcc03601700a004c8258110018, 0x36c130018, 0x8c02600b005501a80a4040019, 0x184042019, 0x1c80dc052019, 0x2080e4052019, 0x25c1240380072019, 0x3081640aa019, 0x3081640ae019, 0x198d06d80e803c01c, 0x337998d04f027003c01c, 0x19ba04f027003c01c, 0xb003800c205702a813c04001d, 0x1e80d405a01d, 0x30817409a01d, 0x3081740aa01d, 0x30817c09e01f, 0xb003800c205702a813c09a020, 0xb003800c205c02b815409e020, 0xb003800c205e02e01600a0020, 0xb003800fe06102e01600a0020, 0xcf4036c0c2021, 0xcf466ec144022, 0x1b6023, 0x34819e705b02b8052027, 0xa801e20db064828c098028, 0x33d19bb08003c41d80d0064828c0e0028, 0x3c81d40e807203601a00c905c02a410e028, 0x67a02000f9074036c1b00d5068030410e028, 0x2000f907403601aa0b505682a4110028, 0xd403e41d00b505682a4110028, 0x6d8324112028, 0x66ec3500f10648298148028, 0xcf4036c150028, 0x4b2028, 0x1a9c06d82b0058029, 0xc405a029, 0x708284076029, 0xd602f01600ad055029011802c, 0xd0a679c3580bc055029011802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x22308003c41dc0e805802bc15a0a604701c005c02d, 0x36813406202d, 0x97006202d, 0xdb04c015407602d, 0xd646a6c2980cc03281840aa02d, 0x9602000ed07403041700ad054828011002d, 0x7682f415a02d, 0x97015a02d, 0x4001e20e8073834017c0af05302380e002e, 0x6d82b810e02e, 0x6b81dc0af055029811c02e, 0x6202f, 0x97015e02f, 0xa8415e02f, 0x82031, 0xd20684c4900e006082f4080034, 0x36819405e02e016a0b20520270130034, 0x1a40d0986d01aa0bc05c02c8148034, 0xdc9036c168034, 0xd20684c168034, 0x4ca034, 0xd20684c16c036, 0x685416c036, 0x172039, 0x6d830008003a, 0x690414603a, 0x1a9cd20830817403a, 0x66302800f905c82a408203b, 0x36c0c803b, 0x36c14603b, 0x7c836419203b, 0x7303901b603b, 0x66e81b603b, 0xdc983f81f803b, 0xdeb03f81f803b, 0x35ea03b, 0x17a03d, 0x4001d00c105e02d41520a60520280110040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x26412e09201c0040, 0x4081c40c2041, 0x1b9306d82040c2041, 0x1bd606d82040c2041, 0x18a045, 0x6bd01d00db06c02300a804c, 0x6bd01d00db06c02b40a804c, 0x100078839c1b60cd05802b40e004c, 0x2a011483c41b60c905c028c11004c, 0x35901cc078836c15a04c, 0xd646a6c19804c, 0x3081740aa04d, 0x96419a04d, 0x353a0e806d836010e04e, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0x30817c0ae04f, 0x77833c18e04f, 0x92419e04f, 0x97019e04f, 0x1b6051, 0x35e9ac7cc603e41d00db06803240ac054, 0xd7a6b1c1a8054, 0x6b241a8054, 0xcc609702300e006d82600c2055, 0xd7a6b1c1ac056, 0x19bacc609702300e006d82600b0057, 0x4081840ba059, 0x7082040c2059, 0x1b2059, 0x2040fa05d, 0x1b9306d82040e2061, 0x1bd606d82040e2061, 0x6e4c3e00ec074036c102061, 0x9601c2061, 0x6f581fc0fc07903a80cc064, 0xd7a83901b6064, 0x1ce067, 0x7882040e2069, 0x1b9205881c80e006a, 0x1b6407503981c806a, 0x7303901b606b, 0x1bd607f03f01e406b, 0x1da06d, 0x3e00f1074034010206f, 0x8003dc1e20e706c0324110070, 0x8003c41d80c905c02a4146070, 0x33d19bb12c04001e20cd06482a4146070, 0x12c07c02000f10740334160070, 0xdb36c2c4c825812407c02000f107503a01a0070, 0x7c02000f107703a01a0070, 0x542070, 0xa801e2071, 0x36c8073, 0x36ca0fe07a835416a078, 0xdc983e01b6078, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0xcc60248114086, 0x36c144086, 0x38c0e606b033818e086, 0xd403a01700af0548290110087, 0x324112087, 0x2bc11e087, 0xe806d835c132087, 0x146087, 0x7382bc14e087, 0x10007c83a01ae0d006482e016e087, 0x67832418e087, 0x73832418e087, 0x8881d00e706c0340192087, 0x7201f20e706c0340192087, 0xd483c81e20ea06c0354192087, 0x88c1a00b00500238118088, 0xcc03601700a004c8258128088, 0x12406601b00b8050026412c088, 0x1a807883241700b00548298148088, 0x2000f907403601aa0b505682a414c088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x11a089, 0x324132089, 0x970192089, 0x1b608b, 0x14208d, 0x7682f415a08d, 0x77833c18e08f, 0x1b6093, 0x7a82f416a095, 0x7a835418a095, 0x6d81f20d705c02dc146096, 0x32c0d605b0278130097, 0x7b82fc16e097, 0x7b835c18e097, 0x4420db06c0354188098, 0x492098, 0x304142099, 0x9603500f907382a414c099, 0x7e02000f907b0324152099, 0x7c82e416e099, 0x7c8304172099, 0xfc04001f20f60740360182099, 0x7c8364192099, 0xcdd663413c09c, 0x1b609d, 0x37c0fe05f82d815c09e, 0x1b609f, 0xf004001c20de06e03601a00a0, 0x26412e030417a0a1, 0x3841820a1, 0x8841e40ea07303901840a2, 0x11483e41c80db06c03401920a2, 0x66341b60a2, 0x14a0a3, 0x14e0a3, 0x15003c41b00c906202e01520a3, 0x1560a3, 0x1660a3, 0x1ce0a3, 0x33180a3, 0xdeb68ff3d00a3, 0x35ea0a3, 0x37240a3, 0x3dc1ce0a7, 0x4b20a8, 0x7c83041720a9, 0x6a81580ab, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7883b419a0ad, 0x3dc0fe077839819c0ae, 0x6082fc16e0af, 0x7883bc19e0af, 0x7883bc1ce0af, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x7c83041720b5, 0x7e02000f907b03a01b00b5, 0x3ec0fe07b83981ac0b6, 0x7c83dc1ae0b7, 0x7c83dc1ce0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x1b60bb, 0x1b60c3, 0x6a83341920c5, 0x1b60c8, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x15009904b024807883bc1ce0cc, 0x1ba0db, 0x1be0db, 0xdc903981c80db, 0x1ca0db, 0x1d60db, 0x1e00db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x33cc0db, 0x35340db, 0x6e4b5ea0db, 0x36ce0db, 0x6f5b7260db, 0x1b66d8583a81cc0e4, 0x3dc1de0e7, 0x1bd6db283f81f80f2, 0x420119, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae141, 0x41814d, 0x37ae14d, 0x418161, 0x37ae161, 0x442195, 0x444197, 0x444199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4461ab, 0x4421ad, 0x4461af, 0x4421b5, 0x4621b5, 0x43a1b7, 0x4501bf, 0x4461c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x4441c7, 0x4401c9, 0x4441c9, 0x45a1c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4421d5, 0x4501d5, 0x4461e1, 0x4501e1, 0x4421ed, 0x4401ef, 0x4461ef, 0x4401f1, 0x4461f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x4441f7, 0x4501f7, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x3615af5, 0x1f807c839c1b60d806082a4110070, 0x1a40cdd09644220e706d82b4152098032813c09a020, 0x7203880e806d833018c088, 0x3a41b6078, 0x36c100061, 0xd4e036c150028, 0x36c0f2061, 0x1ac8073836c0c204e, 0x1ac8073036c14404e, 0x3500f906483041520a3, 0x1af4110036c0c204e, 0x34299bb06d833c09c02e, 0x1bd7d7a07b03a81b40ca03e41b60c105181c00c204d01d00bc05a029, 0xdebec2b37998d0e707002000db05c02b810c06e027010007402f01680a404000e]
def ts : List Step := [⟨0x35e80db030813805a029,82,0x3f00f7010202500280092003000000260021006e0644061016f02cc05740a90150018202780c680c40228044c03d017901d2045804f819000b400c801d017c027604b409b812c01a0061c0a00136027c03340c50146027e021804c00c9016a04d00c4017b00b005f406c01080218059c0a6015802ca05ac0c7018f01fc04380c600ff020205fc044008d031604d4094812a030202940c1013c⟩, ⟨0x68533ce1ac08003a01820b505682a81520a6052022008002c,4,0x1d601a80498118⟩, ⟨0x13206b01820ad055029014202c,5,0x69020603ac08f806d⟩, ⟨0x1af406d818409c029,59,0x3b004a00e0032804840c980ed019006180b7815c02c605480a9818d018804500510113013e05e4074806600da064809d812d026e04b00680187014a04f0066818a02fe0220094812a0302032405a811f010c026009a0188011a04d40840109021606300c5818202ac057c0b2818e⟩, ⟨0xd7a036c0c204e,69,0x25000e00e400000820040029002200f6023803dc064003500e605bc08b006d02a4031408a017900c6017002e806400c401940ca8079031e03f808701090210063002c017b02fa0324043017f019a02d404c013f011004d0046818b014a06040c1010101fe04a409e012a00b400c8055003a025a04dc096013501a006200c3818a⟩, ⟨0xdb06a818409c028,23,0x5fc0be808800be028c0970129025404b409b812c01a0061c0690110019a06280430098027a06200488196⟩, ⟨0x1af506d82600aa00c,11,0x10003804401ec02e809a813f027a00040690110⟩, ⟨0x6d818409c028,36,0x312017805180fb01fa06600568197001001b40bc8065027004b409b812c030e03340c5018b0280060c09b0135027c00040690110010c026004880c9016a04f40cb0188⟩, ⟨0xd7a836c1b0061,33,0xc7024203d8089812301f806100ba816f0186041806e812d026e03400c38140030604d809a813e016a03340c500d501a404400960086013004f40c40091⟩, ⟨0x36c0c204e,28,0xda00380570044015a04c007e812e033406640a200010316033409f810701a4050005d013d0220060c0cb0136027c04b009a818a⟩, ⟨0xd7a83801b60d604c01840b003a,46,0x79001e029a046c037007601b2047406b0077004c002008b006d023e001c0010013010c051006e00d5000202d404c013f020e03480a0013d0220060c0808136027c04b409b812c026a03400c401870314066c0230044⟩, ⟨0x3591a4007383801b60a204c01840aa02c,33,0x9d0140061405c80ca022605100a1817802ee02b8035806c00da04e809c8138026c04f009d813701a006200cd80f6008c0110083805902fa05fc02d00bb⟩, ⟨0x342825c070036c13008703301840aa02d,20,0x17200b80a20143015c01d409d0139027004d80cd8046020e016406c017d00b4001c0008044⟩, ⟨0x6f5b59024807383801b60ad030815c0aa02d0100050010005,22,0x4e805400e405280a40003002a007405c80b6027404e409c0136027803400c4019b0176002008b8137⟩, ⟨0x6f5f3740e006d82600c205802b8154028008,11,0x138020004f0050052c0a2010101fe066c0230044⟩, ⟨0x3591a40070036c13008703081600ae055,25,0x116033e06780ce80bb017c050806001a00016001c02c800101b004e809c8138026c016809a80f6008c01100be817f⟩, ⟨0x7c836c1b2061,48,0x19e00d80670040007002d00268055009e052c087811101a203480d0817b02fa05fc0440181015e02b00c1019c008c0110046012f026003f409700b3020204e807700ea01fe04a409c812a0258060009e017e02f804ec0c4019b⟩, ⟨0xdeb83801b60a304c01840aa01f,36,0x2401b400000960044020801b0045019e017006700a1016801580298038027404e402d0032015404b001d0137033603d80230144029601280220098019202d40888188⟩, ⟨0x6f5c1c00db05182600c2055,26,0x24802a00da00c001d8033019c033c02b8052007801300d1808b0222043809d01390154062007b00460288052c0250044⟩, ⟨0x6f5c1f20e006d82600c2055,39,0x2bc06d01a1010602200208071005001b4042800b000e02b800d0001020e03480d2004a025204a80c0013c02f804ec0968137025803400c40187031406040c1019a034401180220144⟩, ⟨0xd2004601f20db06c035414409802c015c04001c,20,0x9c010002c802802fa00300bf810101fe01680b40106026a04b409b812c000e00040690044⟩, ⟨0x37ae0f906d82b414409803081740a802d,40,0x10001840c48010002c02280478088034c014404e013a025204e40950181030401180a201460002035406f80d2015804e009b004b0156041c0968137025806680d101870314060009e0044⟩, ⟨0x1a9c08c03e41c00db06c03541580a204c01600ae020,25,0x880018005c015806500b201240bb80b0022c04a4095005a01ec041c0b40106026a04b409b812c000e00040690044⟩, ⟨0x6f5c1f20e006d8288130061,56,0x360350007817d0112044c03280590110004c0bb80b0034c01dc0368051000c069c04e01a800ac012c05300070156037c06a8001020e03480948138026c04a802d00aa025a04dc09601870314066c0c0818201ec01180220144028e052c05601a5030004f00cd01a2⟩, ⟨0x342824807c83801b60d5053018408002c,15,0x3900908113012c05dc074806b00da04ec09600d00310061c0c501a2⟩, ⟨0x25c08c03801300570200080032005,7,0x280410029012c012407b0007⟩, ⟨0x1bd7dc9e6f331a0e006d836013006102c015c0a8005,28,0x6c010001c004d00a2027008b01ab019e033805a0056014c040409d00ff027202a80c3818a0336066802300440288052c04c0188⟩, ⟨0x6f5c1f20db06b828c0c205d02680b4032005,44,0x1e205680418150022800fc0210063031200d80090038019e01340670051016804e809c812c02f804ec09b819b030206080cd01a2008c042008480fe021c03fc0808086013004440c4017b02fa05fc043808b⟩, ⟨0x6f5f72798d070036c0c205c02c00e8032005,14,0x680ce0098033c029805700ac04e809c80aa0310066c023014b⟩, ⟨0x6bd01d00db06c02600a804c,14,0xb080f501ca039c095809b014004b409b812c030402b00c0013c⟩, ⟨0xdeb83e41c00db04c01840b0005,27,0x6b405781ae03580110087017b02fa06a80bf8087011602600888188021206a40560180027803d80d781a5033406880c3818a⟩, ⟨0x6f5c1f20e006d82600c2058,50,0x1e8081005a00a003000230312018808b006700e0007c010000003600168019012c007405f009d80d0030206080230044028804380bd817d006a06bc0c3818a035405fc043808b013004440c40109035202b00d28180027806680d100f6⟩, ⟨0x1a9c0a604001f20db06c030414607002e013406202d,25,0x9a021400d008a01190312017408b006f00ce01c0055012d026e04b007f010e01fe0404064817d02fe021c0458035⟩, ⟨0x37ae0f9070036c130061,62,0xbb0159024e01fc066012200fa0204008804c000a001c0000020036402c40d88035035e06a80bd817d010c05fc05a8098017c02fc043808b02220438086810c021204200d480ac034a04e809b005a006400e80c0013c02f804ec09a80d00310061c0c5019b030206080cd01a201ec01180220149⟩, ⟨0xf9070836c146061,19,0x5a40a90102031a04100430098011604440998132025a04dc09600d00310068808980b8⟩, ⟨0x1bd707c836c130061,41,0xc015800b000d0048010c02200820068020405a80b40001020c041c06901b40062019405900b8036605100998129026404a80c0013c025a04dc096013501a006200c08182033406880230044⟩, ⟨0x7c836c130061,41,0xc60262048408980c8024606100b780c302ea037406a810601a402f40648086022202f806580b6013204fc0a10090018006d407b013a027204e009b012d026e04b009a80d00310061c0c501a2⟩, ⟨0xdeb03e41b6061,28,0x2ea03f008300c3010c044405f00b6013204fc0a10090018004e809c8138026c04b409b813501a006200c3818a034403a00db012c⟩, ⟨0x1f20f7073836c17e0bd0580288140061,33,0x11501d801e0070007b01ac0478080016f02ae05540650141024c044806e80c3020204e80680188030e062807401b601a4056c08301a2026a04b409b812c⟩, ⟨0x1f20db051018408003a,41,0x11a01b60320073011b02dc05b00b080b50248041409a01b8012a025007e00f701f6047c043013a027004d809500d0031003a006b80d2030e06280db015d02e805d408301a2026a04b409b812c⟩, ⟨0xf906d82880c203a,45,0x5b005e047400a00310190020007d0085031205bc091812801f203740618134012e026003e01b9011004a4095013b01a006200c3818a030206080cd00e8036c05140db800101a405d408301a2026a04b409b812c⟩, ⟨0x7c836c144061,38,0x7c001902f4021005e00ca024c0448061812802a800700b2017d01bc0164046808e011406e80ba8001020c034802d012d026e04d40680188030e06280d100e8036c04b00a281b7⟩, ⟨0x3f00f906d82d8152061,47,0x48007800ef01c203d004a00e6024805700a7816302e405c40a9015302a0054408500e3027404e40968137026a03a009601080212043406480b5023e03dc07e0127030e062807d80860130044404581bb036c03400c401a2⟩, ⟨0x25d11183e41b6061,19,0x1d005b809402de05700680187031403ec07b8086013004440c4008b037606d80368116⟩, ⟨0x3f01c807c836c16c061,65,0x270048012800000ac001203c001f004701c2010c07a009a01ca039802d00320074060009e012d026e03a00960144036e03dc02c017d02fe049c07d8083010e05f009d8031031206040c1019a00da05380920173037a05e408981bc019202d409d010d01f8061c0c500d0010c02600888188011606ec0db01a2⟩, ⟨0x1f807c836c16c061,11,0x5880df01bd02f2044c0de00c9016a04440dd8188⟩, ⟨0xe483e41b6061,16,0x22605e40c681bd02a805880b2012c010c026004580c9016a04440dd8188⟩, ⟨0x22307c836c16e061,28,0x234046c05480c8012a06f40b7816d02b804e80968137025803400c3818a0336043405a80fb01ee021804c01110310022c0dd81b6⟩, ⟨0xfc03e41b6061,38,0xaf009502e003cc06400e2014e02a0069814e02c0070409281bf01f803400cd80d8021a02d407d80f7010c02600888188011606ec07301c001d006d80968137025806880c3818a⟩]
def os : List (Nat × Nat) := [(402,0x35e80db030813805a029), (403,0x68533ce1ac08003a01820b505682a81520a6052022008002c), (404,0x13206b01820ad055029014202c), (405,0x1af406d818409c029), (406,0xd7a036c0c204e), (407,0xdb06a818409c028), (408,0x1af506d82600aa00c), (409,0x6d818409c028), (410,0xd7a836c1b0061), (411,0x36c0c204e), (412,0xd7a83801b60d604c01840b003a), (413,0x3591a4007383801b60a204c01840aa02c), (414,0x342825c070036c13008703301840aa02d), (415,0x6f5b59024807383801b60ad030815c0aa02d0100050010005), (416,0x6f5f3740e006d82600c205802b8154028008), (417,0x3591a40070036c13008703081600ae055), (418,0x7c836c1b2061), (419,0xdeb83801b60a304c01840aa01f), (420,0x6f5c1c00db05182600c2055), (421,0x6f5c1f20e006d82600c2055), (422,0xd2004601f20db06c035414409802c015c04001c), (423,0x37ae0f906d82b414409803081740a802d), (424,0x1a9c08c03e41c00db06c03541580a204c01600ae020), (425,0x6f5c1f20e006d8288130061), (426,0x342824807c83801b60d5053018408002c), (427,0x25c08c03801300570200080032005), (428,0x1bd7dc9e6f331a0e006d836013006102c015c0a8005), (429,0x6f5c1f20db06b828c0c205d02680b4032005), (430,0x6f5f72798d070036c0c205c02c00e8032005), (431,0x6bd01d00db06c02600a804c), (432,0xdeb83e41c00db04c01840b0005), (433,0x6f5c1f20e006d82600c2058), (434,0x1a9c0a604001f20db06c030414607002e013406202d), (435,0x37ae0f9070036c130061), (436,0xf9070836c146061), (437,0x1bd707c836c130061), (438,0x7c836c130061), (439,0xdeb03e41b6061), (440,0x1f20f7073836c17e0bd0580288140061), (441,0x1f20db051018408003a), (442,0xf906d82880c203a), (443,0x7c836c144061), (444,0x3f00f906d82d8152061), (445,0x25d11183e41b6061), (446,0x3f01c807c836c16c061), (447,0x1f807c836c16c061), (448,0xe483e41b6061), (449,0x22307c836c16e061), (450,0xfc03e41b6061)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 402 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1f38f447543a51c30dd869433b19c8c546002de1628ac450427211f08ec46222e11688a044e223110886841e1cf0e6873038c1be0db865c2a614a0a384f026e12509204401f00ef07303841b80c705f82e415208c045022010807503081600ac04701f80ec06c003 else (if page<2 then 0x466a2f913287b42b215106c82040ba028fea7f33f21f70f927b43d89eb4f567a93d31e5cf2a73137b9bd4de86ee3751b80db66d93671b2cd846bb33e1824bf05e02da16ccb585a82bd951ca8652e2929444a2050a27693ac9a84ad255927091e47e235101c7d43e8 else 0x6d63661b22d8b6beb525a84d24689b429a12c9e64a3235910c7263831a18bcc5d6293111820c0e6042fd97d6be55e52e9171eb855ba2d25672b2f5972b054e2a70534a9894a6a5251e285d4009fc4fda7b93d89e84ec26b13309894c3a5892b690548223511a28d0)) else (if page<5 then (if page<4 then 0x861c292139094848c23a10907d83ac1b60cf055828c0f205101e80cbf9dfa0fa17cd3e09ed8f5b7a83d2de88f33796bc99e42f107843c19e0aefc77d3bd5ddeee77703b2dd6ceae753ba71d06e71735b991cace51720b8bdc38e1170637c5bc4de16ebb719b7edb1 else 0x9a4cd2268b3449a1cd0668133f99f4cf667733a99ccce25c72d19684b3a5952c294449ca45521090748023fd1f48f7c79e3c11dd8e6c72e38f1c58e0c6f23671a88d346963351838b845a623d11c88dc46a22f113888443e21910b88544222030f1877c3a21c30c6) else (if page<6 then 0xac3d61ab0b584ac1d596ac755eaaed55aaa954eaa6d52ea8d544aa0d502a7753aa9a54aaa5350ca8553f69f14f0a77d3b69d94e7a70537a9b94dba6b530e9854bea59d2b294f4a4a51d28694149fa48d23e913482a2651228314149fc4f1276f3a49d0ce1e6d5359 else 0x2be55f1af857babdb5ecaf5d7aabd15e0aedd6e6b5b5a0ac6562eb15589))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 4, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5525 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 388) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg388 : ∀ k : Fin 3, 5525 ≤ seedRef (388+k.val) ∧ seedRef (388+k.val) < 5572 ∧ seedMask (388+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (388+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 388 ≤ i) (hi : i < 391) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5572 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5525) := by
  have h := origin1Pg388 ⟨i-388,by omega⟩
  rw [show 388+(i-388)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5572) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-5525) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg391 : ∀ k : Fin 11, 5572 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 5619 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (391+k.val)-5572) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 402) : 5572 ≤ seedRef (i) ∧ seedRef (i) < 5619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5572) := by
  have h := origin2Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5572 ≤ i) (hi : i < 5619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-5572) := by
  simpa only [show 5572+(i-5572)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-5572) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5619, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs388 : i < 388
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs391 : i < 391
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3]
  by_cases h : i<5619
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5619 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5619) hj
    change Sat f (wantedMask (i-5619))
    rw [q]
    exact outGood f good _ hj
