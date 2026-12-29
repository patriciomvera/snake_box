import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x22009002800c004, 0x10e004, 0xcc60248114004, 0xe005, 0x82408802400a0030010005, 0x6f5c08802400a0030010005, 0xdeb89200ca05500c8030010005, 0x8440ca0440168050010005, 0x6f5c0aa0440120074010005, 0x6f5c0aa04401a80b4010005, 0x54012005, 0x64012005, 0x37af9ba06d813c0880300120064018005, 0x37afa4010e836c18c0a804c821c0e20650148080018005, 0xb401a005, 0x6630230098030016001a005, 0x37ae04401680a4028005, 0xdebe8533ce2480560110028005, 0x2a806402a005, 0x2a807402a005, 0x6f5c0ca05501680a4032005, 0xd6483901b60d401680a4032005, 0x6bd337598c08c036c1b20c904c00e0040005, 0x1680a404a005, 0x3280b404a005, 0x124019404a005, 0x4a015003801680a404c005, 0x2a813408a005, 0x32815408a005, 0x1ac8074036c1b00c6056819408a005, 0x10e831814c096047022010e006, 0x6f5c0f2068033815c0aa0380100064010007, 0x2b806402e007, 0x8440a00300100038018008, 0x6f5c0a00300100038018008, 0x8c02600b002000c8058028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x4a015006801c00a4048008, 0xcdd89202500a803c8194070008, 0x66e8032009, 0x42009, 0x36c052009, 0x40a03a00f007002400a, 0x1b600b, 0x6f5c1b602d014808001c00c, 0xa603300d805c028013408800c, 0xfc03e00f, 0x13c03e00f, 0x13c05e00f, 0xd7039c1b60aa053021c09e00f, 0x11e00f, 0x1b6013, 0x12a015, 0x2b807c032017, 0x9603800f907883241820ad04c821c05a018, 0xcc02e014009904b0250110018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x36c130018, 0x6630130018, 0x492018, 0x8403e019, 0x19bccc6836c042019, 0xcdd036c042019, 0x2080e4052019, 0x3c80e4052019, 0x3c41c20db03c80e8072019, 0x19ba04f027003c01c, 0x33d00a8051027005001c, 0x2b807c03001740a801c, 0x4900c0030010407a01d, 0x33d00a8051027805001e, 0x3f810407e01f, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x19ba04f0270082021, 0x142021, 0xcf466ec144022, 0x1b6023, 0x1bd7dc9836c10007903a01a00ca05802b811005a024, 0x1bd7dc989601b608003c81d00d006502c015c088024, 0x34819e705b02b8052027, 0x14e027, 0x3727a40cdd03a01b60d8054826405a028, 0x3c81d40e807203601a00c905c02a410e028, 0x1a807403041600a90530264110028, 0x33d01a8074036c1600a60520288110028, 0xd403a01700b00548298110028, 0x66ec150028, 0x4b2028, 0xdeb81d00d8068032811005a029, 0x1bd7dc9836c0f206502c011006a029, 0x6e4f3741780a0036c1800790328160074029, 0x3c81a40ca029, 0x36cc0a303c81a80d2029, 0x97006202d, 0x1b93cde66344b014007f03f013c09c03c810407002d, 0x6e4f4819ba12c05001b60b9054826407402d, 0x3e810407a02d, 0x36819409a02d, 0x3881b40ca02d, 0x5682ac11a02d, 0x5682ac14a02d, 0x7682b415602d, 0x6d82b810e02e, 0x6b81dc0af055029811c02e, 0x6202f, 0x82031, 0xd20684c4900e006082f4080034, 0xda03d01780b805a8290128034, 0xd20684c168034, 0x4ca034, 0x5a829412a035, 0xcdd66302300db04c01e40ae038, 0x172039, 0x6d830008003a, 0x6c281d00db06c021c09c03a, 0x19bb070036c0c003a, 0x690414603a, 0x1a9cd20830817403a, 0x70036c0c003b, 0x36c14603b, 0x66e81b603b, 0xdeb03f81f803b, 0x35ea03b, 0x9740da03d, 0x26412e09200c0040, 0x7002000c105f02e0140040, 0x26412e09201c0040, 0x37260fe07e02040f2041, 0x974182041, 0x18a045, 0x100078839c1b60cd05802b40e004c, 0x35901cc078836c15a04c, 0xd646a6c19804c, 0x6a7419804c, 0x35900e706d83501600a204c821c0e004e, 0x353a0e806d836010e04e, 0x1b92cdd036c1b004e, 0x1b6051, 0x1ac706b03500ac054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x6b241ac056, 0x1b2059, 0xe4070036c0c8060, 0x6d981d40e607203800d4060, 0x1b9207503800d4060, 0xf003841bc0dc06c0340140060, 0xdb30380146060, 0x7802000e106f03701b0060, 0xdb203801b6060, 0x6bd41c0060, 0xd916c2c1c0060, 0x6cd81c0060, 0x1b6605181a80cc064, 0x34820fe07e03c81d40e406102e80d4064, 0xf8072036c0f0064, 0xd7a83901b6064, 0xd9183a81c8064, 0x6cd81c8064, 0xce065, 0x3c81c40d2065, 0xd6065, 0xe6065, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0xe6067, 0x1b6407503981c806a, 0xe606b, 0x7303901b606b, 0x66ec1b606b, 0x1bd607f03f01e406b, 0x11183f81f80f807883b01d00e00680300160070, 0x7c01e20ee07603a01a0070, 0xa801e2071, 0xdc96d941e4072, 0x6e4b616072, 0xcdd83e01b6078, 0xdc983e01b6078, 0x36ca0fe07e03e01e4078, 0x1bd607f03f01f0078, 0x1bd607f03f00fc07c, 0x202081, 0xcc60248114086, 0x36c144086, 0x324112087, 0x25c11e087, 0x2bc11e087, 0x5b826412e087, 0x7d81fc0f807b826412e087, 0x29c12e087, 0x146087, 0x7382a414e087, 0x7382bc14e087, 0x73832418e087, 0x8881d00e706c0340192087, 0x88c1a00b00500238118088, 0x8b41a00b00500238118088, 0x1a807883241700b00548298148088, 0xd403a01700b00548298148088, 0xd403a01700b505682a414c088, 0x3e01d00db06c0354188088, 0x7201d00d8068032418c088, 0x3e01d00db06c035419a088, 0x324132089, 0x324152089, 0x4440e806c03401920c6061028812408a, 0x1b608b, 0xd603b01780b005682a814808c, 0x33415a08d, 0x6b81dc0be05782a814c08e, 0x96435c0ee07382bc15408e, 0x1b6093, 0x6c826412e095, 0x19406a02d0138095, 0x5c8284132097, 0x492098, 0x304142099, 0x6082e4152099, 0x6082e416a099, 0x6082e416e099, 0x7c8304172099, 0x6c8354192099, 0x6c835c192099, 0x708364192099, 0x7c8364192099, 0xcdd663413c09c, 0x13e09d, 0x1b609d, 0x37c0fe06002fc16c09e, 0x1b609f, 0x66341b60a2, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x5a82b41520a5, 0x1a407202d01580a5, 0x8741ec0ee074039c18c0a6, 0x4b20a8, 0x3c41620a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x6a81580ab, 0x6a815c0ab, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7883b419a0ad, 0x7883bc1ce0af, 0x1820b1, 0xa801e20b1, 0x1b60bb, 0x35ea0bb, 0x4b01e007883841b60c1, 0x8083c41c20c1, 0x8083e41e20c1, 0x1b60c3, 0x1b60c8, 0x3c41a20c9, 0x7083641aa0c9, 0x7c83641aa0c9, 0x7083641ae0c9, 0x7c83841b20c9, 0x7883a41ce0c9, 0x3e80fc07c03d41c80d4, 0x6c8b5ea0da, 0x1ba0db, 0x1be0db, 0xdc903981c80db, 0x1ca0db, 0xd7a83c41d20db, 0x1d60db, 0x1e00db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x6f5b3760db, 0x33cc0db, 0x35340db, 0x6e4b5ea0db, 0x36460db, 0x6f5b66e0db, 0x36ce0db, 0x6f5b7260db, 0x8083e41e20e1, 0x1fa0eb, 0x1fe0eb, 0x35ea0eb, 0x1bd6db283f81f80f2, 0x410119, 0x420119, 0x37ae119, 0x37ae129, 0x420141, 0x37ae141, 0x37ae14d, 0x40815d, 0x37ae179, 0x442195, 0x45a199, 0x462199, 0x4421a5, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4421ab, 0x4461ab, 0x4421ad, 0x4461af, 0x4421b5, 0x4461bf, 0x4461c1, 0x4421c5, 0x4381c9, 0x4401c9, 0x45a1c9, 0x4601c9, 0x4461cd, 0x45a1e1, 0x4461f1, 0x4421f5, 0x43a1f7, 0x9704b0248, 0xa844b8248, 0x33d19bd, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x366db0b, 0x3725b67, 0x3900e806d835418c088, 0x6e4b3742110e606a01d00db05682a414c0650278090040019, 0xf803b81d00db05682ac06202d, 0x7203880e806d833018c088, 0x6f581c20db06c80e8072019, 0x3a41b6078, 0xd4e036c150028, 0x1af506d82600aa00c, 0x1b6061, 0x1ac8cc6036c15a04e, 0x12e036c172018, 0x6bd41b6078, 0x37afa9d12e03a01b6029, 0x39a0e806d8310110087, 0xd4036c10c028, 0x1b602c, 0xf0836c1b0087, 0x70836c1b0099, 0xe9070836c072019, 0x1c20db05401e4072019, 0x1b60a805181e4070029, 0x1bd7d646a733740e806d82b410e07902780e0052019, 0x70836c1b00a8, 0x140070836c1b003b, 0x37af9bb070836c1b0028, 0x37af9bb070836c1b0086]
def ts : List Step := [⟨0x1bd7cdd83841b60d8,68,0x8c04b00170088010800ac06780cd00c601f80238030002a0128003015f0114053c021809f00f000b403a00b5029a013408101200174053004b8099001c01380b18001018605b0015016b015c045c08780ff021c045808a81130208013c016008c00680418088815b02c4037001d816401ea04500688169020a04ac0b5012a⟩, ⟨0x33742480a0036c18008002080e004000f,8,0x8800bc023804b009403a8074015b⟩, ⟨0xdeb83841b60d8,40,0xaa0104039816e004401b003a0102017402640070163000402ec020002801cc05b40b5012a01d4036008780d301d0043808a811301180418088815b02c4037001d816401ea05a40828114⟩, ⟨0xdeb09202800db0600200070020,16,0x9202e40220063008e012c02500ea01d0056c0b1011800e801f008b8116⟩, ⟨0x3841b60d8,64,0x1ec00c80aa0021025205c00360043026c01d005c01420204048005d00f4028604e809c00990032003806200c6018e058c00100bc008000a007300a3011603b80558118023a047c092007c015e05bc07a8169007603700b200ea022e036008780d301d0043808b0115022602300830114020a04440ad8162⟩, ⟨0x6d8360060019,52,0xd403f006280f600d2007401880330018008804601500136049004d0116022e045400700180002058803a809c023804e009d00d2018c02f006980d8021602a404e80a60226029004a0111020c045004c011e02080414014004000ec01e40b8815b⟩, ⟨0x36c1b0031,33,0x15500d403f006280bf01f001a4030006b02c404e80a280d2018c02f006980d8021602a404e80a60226029004a0111020c045004c017102b604780820105⟩, ⟨0xdb06c02b41560a6,64,0x194003406d804d01620078064005701f802fc033006700d003dc092009a022c045c08a8003001c00040b10138028a034806980d8027e04d80a100ce018c02f405e0106021602a404e80a60226029004a0111020a05300a68078029e054004d80ff020801e401e017202e603ac04c017102b6047807c8114⟩, ⟨0xdb06c02bc15a0a6,48,0x6e03a406080c001ac03c406b801e01f802fc075011702c4000c000813a027804f406900d301b004100a3813f019c031805e80bc020c042c054809d014c044c05200940222041408a003c02e405cc075809802e2056c08f0174⟩, ⟨0x9743800f9078830417c099,5,0x800206038406e8083⟩, ⟨0x36c1b0028,33,0x5402b2058803b00b30134029c08a810b015202740530113014802500888105022801e00a78150013603fc0820079007805c80b980eb013005c40ad811e⟩, ⟨0x6d836015a0a6,69,0x5201c0006806f007300e800e4026004d006a00b40080175006405d000e80ea01d0046403b01280248026808b0117022a0038000816200f0053c0a8009b01fe01d403c809c023804e806900d301b004100980142019c031805e80bc020c042c054809d014c044c05200940222041408a003c02e405cc075809802e2056c08f0177⟩, ⟨0x36c1b00a6,69,0x7000e2020401c80f000980134065802d01fc03c8019015d0292052007b00f802f003a807400760248026808b0117022a0038000816200ea01e404e011c027004e806900d301b004100988140026004d80a100ce018c02f405e0106021602a404e80a60226029004a0111020a045001e803c02e405cc075809802e2056c08f0177⟩, ⟨0x1b60d8,51,0x134016803a006201cc034801a01880314061005302f205dc01e017202e604c00a10075019c00380858128018c02f400080a90248029805200eb0178027404d009c00f2025004c0171022e045808a8113023c04700830114020a04440ad8162⟩, ⟨0x6d82a0132021,63,0x21404380ba00ca0190028805b00bc056407901140126024407180b3014e02a404e80a60226029004800b701ca053c0a8001801fa01d007c007f00e0002401481620248026808b0117022a007000080bc0130047804a0111011c03880a7011a013600f4020004c00ec01e4072017a020a056c07400ea⟩, ⟨0x74036c132021,65,0x10c00dc051809d813301de0330062017b01f0037c03f803500de01b40380074007a0014004804c008000a407500e80296046406800e500ec049004d0116022e0454054809d014c044c052000e0030058800e00010178026008f009402220238071014e023401e00a78150013603fc082007901c805e8082815b⟩, ⟨0x3520e806d82e01600ad0500264128018,28,0x19202f806a803802ac04bc0a0813e026a04cc083011401a0031805e009801520274053011e0226029004a00e402f404140ad8111⟩, ⟨0xd403a01b60c105c02b4152099,47,0x17003780560198052c08c809301a002dc0728124022c045c059809a014e045400e0001011c03880a7011a00f0053c0a8009b01fe041003c80f302280310054809d014c044c0520094022202f004c00e402f404140ad811e⟩, ⟨0x74036c1820b805682a4132018,45,0xf701a802fc06a80fb01de03e800f015601b403640a0813e027204dc097017d026a04c8099817e01ba03a006800e2018c000c00080f302280310054809d014c044c0520094022202f004c00e402f404140ad811e⟩, ⟨0x3a01b60b805682a4132018,61,0xfb02ac02c00a0813e014a04d009a813300a00160041005d00e805fc083009301a001d803c809101c602cc0538090016e0394063012a025a049004d0116022e045400c01620038000404700e2029c046804d80f302280310054809d014c044c0520094022202f004c00e402f404140ad811e⟩, ⟨0x6d82e4152099,31,0x16802e806201bc05880498076016e039405980a701280444095012d0248026808b0117022a01e00a78150013603fc082007901c805e8082815b⟩, ⟨0xdebe6e80aa0440120064018005,3,0x140090028⟩, ⟨0x74036c152099,59,0xc00448044004402c8009800a0292018000880f80300060407980ea01d0046404601140152027405301130148053403c014f02a003fc082017c007a060800e0018012804440070162000202f004c011e0248026808b0117022a0238071014e0234026c03b007901c805e8082815b⟩, ⟨0x3a01b6099,45,0x300088057000400f8005a00a80a4015901e4060c01e818202f8007000c000e029e0004092015001d602f004700760134026c03c80940130038807200ea022e03a008b0115023c04140a7011a0222056c0b1017a⟩, ⟨0x6f5c1b60a804c0154088005,9,0x159029e00400a8001202b400ec0070162⟩, ⟨0x6f5f3740e806d8350150054,24,0x2d005640b3015c029e057804d808f011c053808d015b007603e00a400f201b8061005d80e601d003a806980d8⟩, ⟨0x337411806d8354150098,24,0x2b201080a7801602a002dc04d009b0210041c08b8116022a04140ad817a008000ec00100e601d003a806980d8⟩, ⟨0x1bd7cdd03a01b60a8,27,0x2180b0001b010805400c2815a030c061c093811401f0052007900dc030802f405d8105001c000807300e801d4034c06c0162⟩, ⟨0xcdd03a01b60a8,38,0x9280040038004800b0018011c055c08380a30236026808e811f024806200070002008000a003d80e601d4045c06c00d301d0045808a8105029c0468088815b02c405e801d8184⟩, ⟨0x66ec1c00db,3,0x1d803c815b⟩, ⟨0x3a01b60a8,29,0x14c029a013804f8167004e059805a810a031400a80940059023002b80c4811701fe045808a81130208013c082811102f4037001d8184⟩, ⟨0x19bb06d82600c8029,43,0x480000024003e00fc02f809e01d801380a5014c029a0244047009f0142045c07f8116022a044c08f0104009e00b001a014e0234044404980ae024e046008381090054010805a810a031405e8082803b⟩, ⟨0x19bb06d828c130029,34,0x12803f00400528000014c00280534048808e00ee01e807680ec009e00b001a014e0234058804981270230041c084802a008402d4085018a02f4041401d818c⟩, ⟨0xcdd836c130029,26,0x3e8078011c053c0a68014002a0530000804e017806340c600ff0208013c0a7011a0222058801d8118020e0628082817a⟩, ⟨0x19bb06d8288130065,29,0x78029e01f4047808e029a0018005814c001e000402700eb017803fc082004f029c04680ad809301b800ec0938118020e0628082817a⟩, ⟨0x5001c20db05181e4050019,22,0x3a0061020205280a2014c026a0534021816100ee01e807700ec018603a808b80e8022c04500b1005a⟩, ⟨0x66ec1b6098,24,0x29a027c0a6018f009c06400c700b5021404a80c50118015c045c07f8116022a044c082004f020a04440bd003b⟩, ⟨0x8c036c130064,21,0xa00086042800b00940142041408a011102b605e803d804000760008073019101d003a806980d8⟩, ⟨0x6d81e00d4054,12,0x16c02580840107011c05780898105029c04680ad817a⟩, ⟨0xdeb83a01c00db,44,0x26c050802c0153008401cc06200c6011c005804a809b022604780a7011a0222056c0bd00d1020a03cc0c58114008002ec0c98006005000ec007000201cc064407400ea01a603600b100dc014c06480938184⟩, ⟨0x6f5c1d00db,30,0x39008d008604240838194032600180530192024e04140a7011a022805e806e007b005000ec007000201cc06440c200e801d4034c06c0162⟩, ⟨0x1d00db,37,0x7024c00700090016011c055c08380a30236026808e811f024806540010040005001ec073019100760610075011701b0034c0740116022a04140a7011a0222056c0b1017a⟩, ⟨0xdb,28,0xe403980b28091032200ec093810901c8047c04a80ad02200560089010b032c05e80ad811102280538082811a023c044c07400ea⟩, ⟨0x6e4b6160e5,6,0x5400ac015402d00a90151⟩, ⟨0x9402a00d003801680a4010005,2,0x130017⟩, ⟨0x33d00a805100a003c01c,3,0x39c0228048⟩, ⟨0x358fa4106b03080ac03a,5,0x780200053c0488092⟩, ⟨0x8c02600b005700f8064028008,3,0x8c01b003e⟩, ⟨0x1b6507c03c81d6078,3,0x2dc0908122⟩, ⟨0x6bd41c8064,4,0x14404340918197⟩]
def os : List (Nat × Nat) := [(365,0x1bd7cdd83841b60d8), (366,0x33742480a0036c18008002080e004000f), (367,0xdeb83841b60d8), (368,0xdeb09202800db0600200070020), (369,0x3841b60d8), (370,0x6d8360060019), (371,0x36c1b0031), (372,0xdb06c02b41560a6), (373,0xdb06c02bc15a0a6), (374,0x9743800f9078830417c099), (375,0x36c1b0028), (376,0x6d836015a0a6), (377,0x36c1b00a6), (378,0x1b60d8), (379,0x6d82a0132021), (380,0x74036c132021), (381,0x3520e806d82e01600ad0500264128018), (382,0xd403a01b60c105c02b4152099), (383,0x74036c1820b805682a4132018), (384,0x3a01b60b805682a4132018), (385,0x6d82e4152099), (386,0xdebe6e80aa0440120064018005), (387,0x74036c152099), (388,0x3a01b6099), (389,0x6f5c1b60a804c0154088005), (390,0x6f5f3740e806d8350150054), (391,0x337411806d8354150098), (392,0x1bd7cdd03a01b60a8), (393,0xcdd03a01b60a8), (394,0x66ec1c00db), (395,0x3a01b60a8), (396,0x19bb06d82600c8029), (397,0x19bb06d828c130029), (398,0xcdd836c130029), (399,0x19bb06d8288130065), (400,0x5001c20db05181e4050019), (401,0x66ec1b6098), (402,0x8c036c130064), (403,0x6d81e00d4054), (404,0xdeb83a01c00db), (405,0x6f5c1d00db), (406,0x1d00db), (407,0xdb), (408,0x6e4b6160e5), (409,0x9402a00d003801680a4010005), (410,0x33d00a805100a003c01c), (411,0x358fa4106b03080ac03a), (412,0x8c02600b005700f8064028008), (413,0x1b6507c03c81d6078), (414,0x6bd41c8064)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 365 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x24f122c90e47f23f11a88c045d20d0fa07a23761b38d846a033b19d0b7856e2b114a8a084f82791278904462228111883c4181d00d986542a81530a803f01f00f307703901780b9047022810c08403c81d40dc06a03081800bc055026811c08603e01d80dc06c003 else (if page<2 then 0x51a28514009fc4f7276134a9894c3a5b52d29624ada4c51dc8d4468a2d513287b41b208102e7f03f51f98fc27d63e59f18f7c7b43ac9d50e5a7133801bd0dde6d73691b40d966a034799f0c4a61c30497e0bc45cf2cf1670aec55429c9480a3251126612c095a49f else 0x765bb21d6ce9c741b9c5cc4e5d72d3959caae3671a38bdc1adef6d8b6b5b58da46cc35edac8d636acb54daa0d4e6a6b529a92d486a2b4a5a00cff67f33ed9f4cf0674b2ed974cb164a31c58e0c6962f31758acc445f72f2976ab865c2add1672ac1549aa054c4a53)) else (if page<4 then 0x915473e39b1c78d9c6a234d1a58ce466a32318a8ba45c22a313c899c47a23911a88543861930c3857c29213909b84d426612308d84542060eb06d81fc02dffcfe77ddbee1f44f8b7c13de1ec0f5b7a7bd2de8af327973cb5e24f10782bbf1ddeeed773bb65daced4 else (if page<5 then 0xa75d3829b74d5a5f52ce9594a7a5352929474a1a50527e929492a48d20a8f543aa0c4fe27eb3b79d24e8673f3879bdcdea6f33549a4cd2268f3469a2cd126873429a0cd0267f33e99eccf267733a99ccce266d31196b4b4659f2ce966cb2a58527292e495a4ab233 else 0x168eb45da26d11683b40d9f2cf767ab39d9c6cd7662b2f596ec9f63fb1457e6bd15dbae7d6e6b6d5a5ace564ab1d58bac55626b0f585ac2560eabd55daa5d51aa8352ba7cd3c29df4ec))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 19, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 339) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg339 : ∀ k : Fin 4, 5525 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 5572 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (339+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 343) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5572 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5525) := by
  have h := origin1Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5572) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-5525) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg343 : ∀ k : Fin 3, 5572 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 5619 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (343+k.val)-5572) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 346) : 5572 ≤ seedRef (i) ∧ seedRef (i) < 5619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5572) := by
  have h := origin2Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5572 ≤ i) (hi : i < 5619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-5572) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5572+(i-5572)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-5572) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg346 : ∀ k : Fin 1, 5619 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 5668 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (346+k.val)-5619) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 347) : 5619 ≤ seedRef (i) ∧ seedRef (i) < 5668 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5619) := by
  have h := origin3Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5619 ≤ i) (hi : i < 5668) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5619) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5619+(i-5619)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5619) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg347 : ∀ k : Fin 5, 5668 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 5727 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (347+k.val)-5668) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 352) : 5668 ≤ seedRef (i) ∧ seedRef (i) < 5727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5668) := by
  have h := origin4Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5668 ≤ i) (hi : i < 5727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-5668) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5668+(i-5668)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-5668) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg352 : ∀ k : Fin 13, 5727 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 5775 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (352+k.val)-5727) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 365) : 5727 ≤ seedRef (i) ∧ seedRef (i) < 5775 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-5727) := by
  have h := origin5Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5727 ≤ i) (hi : i < 5775) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-5727) := by
  simpa only [show 5727+(i-5727)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-5727) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5775, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs346 : i < 346
  · by_cases hs339 : i < 339
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs343 : i < 343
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
  · by_cases hs347 : i < 347
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs352 : i < 352
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State6]
  by_cases h : i<5775
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5775 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5775) hj
    change Sat f (wantedMask (i-5775))
    rw [q]
    exact outGood f good _ hj
