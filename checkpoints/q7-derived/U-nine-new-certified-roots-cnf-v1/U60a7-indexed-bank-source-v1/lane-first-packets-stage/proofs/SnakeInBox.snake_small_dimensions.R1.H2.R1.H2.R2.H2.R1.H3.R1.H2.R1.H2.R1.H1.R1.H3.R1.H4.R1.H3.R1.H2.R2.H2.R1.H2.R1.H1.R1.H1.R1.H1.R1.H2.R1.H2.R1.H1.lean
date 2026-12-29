import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xdebebd03300e106002e014009904b022008002400c0030010006, 0x6f5c0ca0440148050018006, 0x5401a006, 0xb401a006, 0xe806402a006, 0x1a806402a006, 0x2a806402a006, 0x2a807402a006, 0x9402a006, 0x11402a006, 0x1680a404a006, 0x1a80a404a006, 0x3280a404a006, 0x1a80b404a006, 0x32813408a006, 0x32815408a006, 0x10e007, 0xdebe84811e0870280080018008, 0xcc6046013005801c0080028008, 0x32009, 0x52009, 0x1af5cf402600c2009, 0xdeb82a40c2009, 0x6f5c0b803c010007402800c, 0xa200d, 0x6f5c0bc03e010007c02c00e, 0x6d9c2e00f003f81b00d000f, 0x460130038010006402c014, 0x46013003701a807c032014, 0x92023005701c0080032014, 0x6f5c0b8035016808003a014, 0x13405a01f40f203801a80b4048014, 0xdb382d010207e01c00d4048014, 0x1c806402e015, 0x347c0b605a006402e015, 0x2c80e4032015, 0x66014009904b021c0b2015, 0x9940ea015, 0x12a015, 0x46013005801c0080032016, 0x12e017, 0xd1f06601b008804380e4052018, 0x6bd41c00c8060026410e0790280100052018, 0x54012806c03401920c605c0280132096047021c052018, 0x1aa0c605c029814009904b023810e018, 0x1b00c605c029814009904b023810e018, 0xcc606601b00a004b025010e018, 0x6c03181700a604f826410e018, 0x11883601700b5050026410e018, 0x67983300d805c02d410e018, 0xcc02e014009904b0250110018, 0x6630130018, 0x6798130018, 0x6798142018, 0x492018, 0x13405a01d0070035016809003a019, 0x37ae05c01a80b403a019, 0x46013005802a80e0040019, 0x6798042019, 0x1c80d4052019, 0x3c80e4052019, 0x68f82500b405401a005a019, 0xbc02000f2068033815c070019, 0x25c1240180072019, 0x3c81640aa019, 0x3c81840b2019, 0x679803c01c, 0x679813801c, 0x3e80f405a01d, 0x2b014403c01900ba05902b012008a01d, 0x30817409a01d, 0xcf3028813c01e, 0xd7a83800f206802c0140070020, 0xa2021, 0x67980c2021, 0x4a00d003801800a404c024, 0x4a015006801800a404c024, 0x4a00e206701c00dc052024, 0x2500a803400dc052024, 0x2500a803400e0052024, 0xdc983f81f80f003881b00d00650280110060024, 0x6f5c10207d0340194088024, 0x3380bc052027, 0x1bc0ce027, 0x14e027, 0x19e607c826410e028, 0xcf302e010e028, 0x6798150028, 0x6798162028, 0x4b2028, 0xb803c00e206502780bc05a029, 0x4a015007903400d405a029, 0x6bd41f00a803400d405a029, 0xdeb81d00d8068032811005a029, 0x6f5c0f206502a813405a029, 0x132096049017009403c01000710340194060029, 0x3c80e406a029, 0x1af512e05e00f8079030816006a029, 0xa804b0128034019c070029, 0x25c07001e4072029, 0xc90588180080029, 0x35ea2580b803c00c2029, 0x1af507801c40d2029, 0x960152029, 0x35ea2580b804041f2029, 0x684815802c, 0x4ba02c, 0xf006002a006202d, 0x3881b40ca02d, 0x5682ac11a02d, 0xa804c8258124013809802e, 0x54026412c09202e008003881a009c02e, 0x4c825812401840a202e, 0x684835c0be055029811c02e, 0x43a0fe078039819c0be057829811c02e, 0x684815c02e, 0xb803c00fa071034019c09e030, 0xa2031, 0xa800e2031, 0x9743e81b407c03c41da0d405c02d4128034, 0x68f8168034, 0x4ca034, 0x3e81e40ea035, 0x68f816c036, 0x3c81dc0ce037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x9240b2039, 0x1a3e05b021c0f2039, 0x172039, 0x2040fe03f, 0x6b2018e0c00438138090040, 0xc80600218090040, 0x35ea0e10640284090040, 0x1a3f0640300090040, 0x1a9c0640300090040, 0x6bd41900c005081e40b2040, 0x7e03000fe040, 0x600284132040, 0x6a68180040, 0x2e81640aa045, 0x1a40ca045, 0x1d40ca045, 0x18a045, 0xa804c825812402b809c04c, 0xd4e834409c04c, 0xd4e84001f20ec072838415a0a003001580a804c, 0x4001d80e106e036019a0c405002300c004c, 0x4001d80e507083601aa0cd05002300c004c, 0x10007603841b00cd06202740c004c, 0xa804c8258124023c10e04c, 0xf106e03341880ad050023811004c, 0x3d01e40ec06e03541a00cd062025011804c, 0xd4e87301ca0e106a834015a04c, 0xd646a6c19804c, 0x6a7419804c, 0x1840a204d, 0x6d9c2e00f004001a00ce04d, 0x9602e00f003881b80d004d, 0x3c41d80e7070034019e0a9046021c0e004e, 0x1a9d077839c0e004e, 0xd646a6c19c04e, 0x6a7419c04e, 0x1840a204f, 0x1c40a204f, 0x1b0b07803800a204f, 0x35ea0f004001c40d004f, 0x5c01e008003881b00d0050, 0x36ce0f003e81b80d0050, 0x1c40c2051, 0xd4e89904b024807883bc0c2051, 0x1a2051, 0xd7a6b1c1a8054, 0x6b241a8054, 0x3c81840b2055, 0x3c81d40b2055, 0x6b241ac056, 0x3c81840b2057, 0x17403a81a40ba059, 0x1b2059, 0x1ba05d, 0x2040fe05f, 0x8b03c00f207883a81d00e106c02800e0060, 0x1b0b07803800e0060, 0x11183841b00d6067027411a060, 0x4c824805e82d413a060, 0xf003f41f20e106c0334140060, 0xf003841bc0dc06c0340140060, 0x2a012e03e4172060, 0x1b0b07303901c0060, 0x6bd41c0060, 0x36ce0f204081c80e2061, 0x36160e607202040e2061, 0x6f5c4620e0068028011c061, 0x9601c2061, 0x6bd40cc064, 0x6bd41c8064, 0xce065, 0x3e81e40ea065, 0x1ca065, 0x6bd41cc065, 0x6bd41cc066, 0x3f81c40de067, 0x1dc0de067, 0x3f81e40ee067, 0x5c01e008003881b80d8068, 0xd7a81e40e2069, 0x1f40ea06d, 0x1da06d, 0x6cdc1f00f207803a80f0070, 0x7c01fe0f1074033415a070, 0xf803fc1e20ec0740340160070, 0xf803f41e20ee0740340160070, 0x7c01e20ee07603a01a0070, 0x7c02000f107603a01a0070, 0x1b0b07803981c8070, 0xdb283c01d6070, 0x6d9c1e0070, 0x542070, 0xd7a82040f2071, 0xa801e2071, 0x1b6707e03c80f8072, 0x35ea073, 0x1ea075, 0x6d9c1f0078, 0x6bd40fc07c, 0xfe07d, 0x6bd41fc07e, 0xd7a83e01e0081, 0x202081, 0x8a41d80d005e02c015a0a40500230110087, 0x88818c0a604b0238110087, 0x8a418c0a604b0238110087, 0x264112087, 0x2a4112087, 0x116087, 0x1d00d005c02d415e0ad0548280118087, 0x8c41ae0c605b82a411c087, 0x27c11e087, 0x2bc11e087, 0x31c11e087, 0xa804c8258124033011e087, 0x33c11e087, 0x126087, 0x5b826412e087, 0x6b826412e087, 0x6d81f20e705b82c8132087, 0x6a6c1e00e5064028413e087, 0x88c1c20cf05f02dc13e087, 0x146087, 0x5782a414e087, 0x37ae0f006402e0152087, 0x12c02e0152087, 0x67832418e087, 0x6b832418e087, 0x73832418e087, 0x6b833c18e087, 0x73833c18e087, 0x7201f20e706c0340192087, 0x8801a00b00500238118088, 0x88c1a00b00500238118088, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x2a012c088c1a00cd054828011c088, 0x8a41e20cd056828011c088, 0x7201ca0d8068032418c088, 0x324132089, 0x221070833416a0ad04f026412408a, 0x2b413a08d, 0x33413a08d, 0x33415a08d, 0x8741fe0e105b827c12c08e, 0x6a8274132095, 0x36c0f305c02dc14c096, 0x492098, 0x5c82d4152099, 0x5c82dc152099, 0x7c82e4152099, 0x25c1240380172099, 0x708364192099, 0x7c83841b2099, 0x679813c09c, 0x6e835419a09d, 0x5f82dc15e09f, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x679b31a0a2, 0xd603f419a0b505802b41540a4, 0x8c01e80ec07403941880a4, 0x5a82b41520a5, 0x4900e507003001520a5, 0x124039416a0a5, 0x3c01580a8, 0x4b20a8, 0x3c41620a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x6bd45401f008003c419a0a9, 0xd7a83c41d20a9, 0x6a815c0ab, 0x4ba0ac, 0x76839419a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x7e83b41ca0ad, 0x7883bc19e0af, 0xdb389201e20b1, 0x6c81680b3, 0x4ca0b4, 0x7c83d41aa0b5, 0x2210fc04001f20e807283601700b7, 0x7e02000f907a039c1b00b8, 0x26412e09201c00c0, 0x72835419a0c5, 0x3a41ca0c5, 0x3841a20c9, 0x3841a20cd, 0x3c41a20cd, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0x70837c1ae0cf, 0x3c41c20d1, 0x7c83841b20d5, 0x4041fa0dd, 0x1af512c03e01e00e0, 0x4041e20e1, 0x6bd41cc0e4, 0x1ce0e5, 0x3b41d20e5, 0x35ea0eb, 0x5420f0, 0x1b6708083e41e40f1, 0x35ea0f3, 0x6bd41fc0fc, 0x37ae119, 0x37ae129, 0x37ae135, 0x422145, 0x37ae14d, 0x42a159, 0x37ae171, 0x420175, 0x428175, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4521a9, 0x4581ab, 0x4581ad, 0x4521af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4521c9, 0x4421cd, 0x4401e1, 0x4461e1, 0x4601e1, 0x4601f1, 0x4601f5, 0x4441f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x542259, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x37adbc1, 0x19e9, 0x37ae0f005402000e206803380c005e029, 0x6f5c1f20f006402b010e060, 0xd7a83c01900c00400194090040, 0x6f5c0aa04d0120050010006, 0x353b9e615009904b02480788344018008, 0x3617a9dd0909201e20e8050026410e07903800d4050015, 0x353a0f80788344040019, 0x6a7742408f043818403200c, 0x6d9f3cc1e008003c81c20d806a8340140060, 0x53019806c030815409a006, 0xd4ee8f81e20c8060021c0d2040, 0x1bd7db3e8f84b010007e83b01b80cd056821c0d004c01c80b4032014, 0x1af5d1f09203500e807282d41600a90530220052027, 0x35ea0f107683340d004401800b404800c, 0x19e605a826410e028, 0x4001e20c80600120080019, 0xdeb81e40d006502680d405a006, 0x35ea0f803881a00ce04d01c00dc06a02d, 0x4a01f20b904c81a0052024, 0x353ba3e08003c41900c005a021c080018, 0xd4ee7982000f907882d410e018, 0x49006002000a404a006, 0x33cc248078838419a0c005a82801100870300154098015, 0x35eba3e12e84001e20e106682d41600a004c821c0f206802a8130048014, 0x353ba3e08003c41b20c8060021c080018, 0x353a10007883801900c0050026410e0790340100052018, 0xd4ee8482000f107083601aa0c805a821c0c2018]
def ts : List Step := [⟨0x1a9dd1f04001e20e106c03541900b504381a0080018,25,0x50022a00a8018816002d806580c4819b0022053c0bd015202fe05ec0bc8177006e00d8075818f006a05d00ba8144⟩, ⟨0x35eb9e612e89204521f40da03e01e20d406802e016a0a0044021c0c005502680d0052024,21,0xe8021c02ec092804400f00318004002700be0610008817f02f604d000a80e202f401ac097007a⟩, ⟨0x6a7747c10007883841b00d406002d41500870340180048018,33,0x198032e02740ce816602dc05780ae003100c200a8041817100a0049c0a9017f02f600d809a003701d6063c01a80e2032a05d00ba817a02f205100578177⟩, ⟨0x353ba3e08003c41c20d806a030016a0870340180080018,23,0x2e006f016c02be05cc018803200d00454096019e032c00440a6014f02f205dc01b8036031e00d40ba0175⟩, ⟨0x2000f10640300090040,39,0x3480c5009d01b004ac0b68031022a04b006f012702e603100cf80af033805100cd019901c406540c78194006a00d80c8001102e805d40bd015502fe05ec0bc8177031602240430088⟩, ⟨0x347c25d09403c41b00cd05a828013208e04381a0052018,13,0x11500a000c8015015e0214002c097006b002205d00ba80eb⟩, ⟨0x35eba3e07883801b00d006783341800b5050026410e07903400c0052018,32,0x60040c08d8149021e063402a810702c201300af000c025800c803d01270230019009d0171034200440ba017502a405fc0bd80eb026800dc0bd00f4⟩, ⟨0x35ea25c124038018008003c81a00b0029,10,0x3d806200fc01e8032013a02b405fc0bd80c0⟩, ⟨0x6bd43e01ac0d503c41a00cd05c02d41600ad054828010e070,8,0x25a04840a800d4024603b80960110⟩, ⟨0x35eba3e124088819e0a804c821c0f2068030814405a029,21,0x103019603a407b005300aa0208038807a009a0140093805c02a405fc0bd80eb00ec03d00058011⟩, ⟨0x1af5d1f03c41c00cf066830016a0a004c821c1000790340144052018,26,0xd20115034a058c0b1010602100440097006b034602d40d100eb026800dc0bd0076015605b406180f4015a03000bf817b⟩, ⟨0x1a9dd1f03c41c00c8060026410e08003c8100052018,40,0xe8014c09980cb01ae0284096011002600130028012e00c2003009d0079026c06980b680c301e8029004e80a5013c02ac0568076005605d4008815202fe05ec0c580c002f205dc0460037⟩, ⟨0x6a744c825812403c41d00e0066828010e051,17,0xc302da026006b80dc01580278055817f02f603000bc8177027e04c00970171⟩, ⟨0xd4ee8484b010107883a019a0b4050026410e06801c00d4030008,48,0x132011c0a3001f01be0244022002000000448012802f01ee02bc059015e016002cc05a810a009200480d4012001f603800a9817f02f603880a7014f02f4012c060014802f205dc0ba00eb026c04b8002000e00d605c401b8011⟩, ⟨0x353ba3e08083c41900c004c821c080018,59,0x48804880c300000614070818601b802000c9007d0262049006280c60024064404f009d03520038002007c025c01ac03c8136002e04b008b008302e2063c02c005700b4069c01b817802ec0234008815a02fe05ec0c580e701c405380a7817a009603000a4017902ee05d00ba808c⟩, ⟨0x19e604381e4072019,3,0x15c01e8083⟩, ⟨0xd7a89700f2075030816006a029,5,0x7b00c405680bf817b⟩, ⟨0x35ea1f0078834019a0a903e81e40ea070,8,0x284035406300e501900390094012c⟩, ⟨0x6a743e00f1068033415207903b81d40e004e,14,0x6580a2019c035807180df035a04b0094014f02f403800bc8177⟩, ⟨0x1a9dd1f04041e20c8060026410e040,42,0x35800b02e4014002c0127035c05b4061809d01b80620052809e01560064024807f00fc06ac0c3804203540230008815202b405fc0bd818b01ce03880a7014f02f4012c060014802f205dc0ba0175⟩, ⟨0xf10640300090040,63,0x14002c00a1029204ec04d018e00d6047008780a4013a04e802200a5013c02ac03b002601c202bc002800300120028013804900fc00e800981ab030e010800b0034022806bc02580c001c405200a700e70340062c008812002e805d404400fb010c053c0bd015202a205680bf817b02f205dc0448180⟩, ⟨0x35ea0f003c819c0b0038,15,0x34406780e3019a033803f807e02ae05680bf817b01a0037406d817a⟩, ⟨0x1900c003c8120080019,55,0x2c027007c00b403bc0b9012600d404b804d816902d805a805e8140028602bc060008a0082010805a81b1020402c8049809d007e027c07a00c5018c02900c180a8035603740680011010c05d00ba808802a4055c0ad017f02f6053406d81b002f405e40bb8089⟩, ⟨0x679854012805401a00ce038,3,0x18c02c0127⟩, ⟨0x9401c40ce03801b80d4052006,2,0x6004e⟩, ⟨0x1ac9d4de8f81f20f0072834019e0cd064021c0d00670270130070019,39,0x3f00748092021201680da010201f200a405900480038007800e800600f801e409b0114025404a408b80fd01d806cc07d801102a405440bf817b029a036c0bd0179007605d00ba80f4⟩, ⟨0x64030010006802c8120080019,36,0xf401bc01e0181024e015c07e8081010606d4049809d013e031406300a4030602a0046808602e805d4044015702fe05ec03b80db029a06c007101b202f405e40bb8089⟩, ⟨0x6a744c825812404001e00d806202b41400680338180052027,25,0x14101be025403a812f022001bc04e80a0018c015002980c7029e03800ab817f02f601dc06d817a029a03000bc8177⟩, ⟨0x353ba3e08003e41e00c8050021c0d006002c8100072019,46,0xb7816b0272062409b813e015e0274008000f018a032c0db80910000013403d003e0008065801e012700d6015c07e804000480204041801102e805d40a7815200ee036c0bd014d002802d4060018202fe05ec0bc8177⟩, ⟨0xdebe8f81f20f0064021c0d006503000e0052019,24,0x700240021800200080074003006b00f801e405f012a0252045c07e8050001a00440ba017502a405440a9814d⟩, ⟨0x6f5f47c0f9078032010e0680328180070019,26,0x1c00900086000000e8006001c001003e007900d604a8094817200ac016002b805a037200440ba017502a2054c0a68014⟩, ⟨0x32018006802c8120080019,60,0x1280238050013200720330045800000b4010c010801e001c00100da001d000c01ac03e0079022802f80950129022e03f40d980c5018c06e80dc00870304030006080e7036c0044043014f01c005480a8815702fe05ec0a680db0360005001d817402ea022007101b202f405e40bb8089⟩, ⟨0x37afa3e07c83c01900a90438160070019,14,0x118013005004a8094811701fa048007d8151002800ec0ba0175⟩, ⟨0x35eba3e07c83c01900870340160070019,13,0xd018a01400d98058037800440ba017502a405fc0bd814d⟩, ⟨0x6a773cc10007c82e016a0a0033018008a006,18,0xb7816b0272062409b8145027c02bc04e8010001e053c0bd00c0019603140bc8177⟩, ⟨0x3201800680330120080019,49,0x1a0036021005b804301c600880028052000006f80368183018a036c00a003b00d201e401e0004001601ac0b9014d0022021c0600066024e03f40ab817f02f6015c04181bd037603880d9017a036005d00ba8088010c05e40bb8089⟩, ⟨0x4001f20ec07283841aa0cd05002300c004c,2,0x4b0145⟩, ⟨0x6f5f6cf9e608003c81d80e106c03341880a004601c80c004c016808002800c,8,0x8a037c00c0141016c011004a8097⟩, ⟨0x1900c00340120080019,63,0x6300a080df00ea01bc08a011a038202440000007015e07000978110013a0280063005400a6031c0df804d010e002c00200c000d601e8034806602e400f0093012700ae03f404181bd03760044043014f01c005480ab817f02f601dc06d814d0360005001d817402ea022007101b202f405e40bb8089⟩, ⟨0xc80600120080019,51,0x1180ab015402b2056005a00380072023c0218000003c0074003000e000801f003c81bc00d604500950129010605c802b005800ae016803381c201c406c801d8014002202180ba0175011005440a9817f02f6053406d81b002f405e40bb8089⟩, ⟨0xd4ee7984b02210fc04001f20f006c03101700b705001a00c8060013808002800c,23,0x704088009d0140052c02a0138018a03180a780e002ae05fc0bd80db02f401ac0970172029a03000bc8177⟩, ⟨0x353b9e60db06c82000f905c02dc14009904381940c0045,8,0x26a03e00df00ca018e00440bc8177⟩, ⟨0x6a773cc25811087e03c01b607c83c016e0a004c821c048014,39,0x2f006f809d015402800250054038803140e280910000053c070001500d20010035817200220468060006602ae01340340077029a064c033805601b605e80a9017f02f605e40bb8165⟩, ⟨0x6a744b02210fc04001f20f006c02e016e09d03401900c0027,17,0x9d012e028009e014b00a804e006280c602ae05fc0bd80db02f403000bc8177⟩, ⟨0xd7a87e02000f906c02e00e2068032811005a029,7,0x38409c805e00da03280bf817b⟩, ⟨0xd4ee8f84b00f9078021c080018,57,0xfa00e6047408880f000e8046c029814a038e031406301c8001407180b8016b02ce03d80b0015d02b6057002a807c0054064c026804f00a004680cb00c000d601a4033006802e400440a9015702fe05ec03b814d006e00d8075806700ac00d40ba017501b605e80bc8177⟩, ⟨0xd4ee8f81f20f0064021c080018,11,0x45c07e8127039205fc0bd817902ee00d40ba0175⟩, ⟨0x1bd7d1f09641e00c804c821c0e2067,11,0x6d003c807c022a045804180fd024e01680088152⟩, ⟨0x353ba3e12c03c01ca0e105c828013208e04402000f2067,34,0x5880af0100026c03e816900f8041408b00590366018c0d8808302e805d40a9015a012602a0088012e02e4053404e809f02ae05fc0bd80d001b605e80bc8177⟩, ⟨0x640300090040,42,0x3d007000b8060402b80fd039801ac0b90147039603d005200a8018a0318068018301c403980e500eb006a00d801b81c300ee036c0a681b002ae05480bf817a02f605e40ba017702ea02240430088⟩, ⟨0xd7ae8484ba22911183601920b705802801100870320180052027,22,0x8e8072023601b805d010700e803fc08000f200a6042c06280c600d604b80ba013d018001540b40164⟩, ⟨0x37afaf5d1f09601e00c9054028013208702000c0052018,33,0x7a00c001740730104019407380b4015d02bc01f0015004d009e014008c813d00ce019406000db00cc05e80860175001601ac0b9014d002200dc0a90157⟩, ⟨0x6b23537a120b803c011e087038819405a029,5,0x5b00e8028c07880f4⟩, ⟨0x6b2342425d11488842e012807803601a00c005c02c013209604381c40d00650240100060018,29,0xf00a20270053011f023c04400428101020e00b00e8006d02fc05e00bb008d029a04b8046010c039a03ec005805702e801ac00880c9⟩, ⟨0x37afa3e12c03c01c20c005c026410e0680328120080018,58,0x8680f300f201e802e00d3006000b8082010101b203680e8811302ce05a00ad815e02b801940008119018804f40be017d02f005d8046812e021803b407a8004002a00dc0ab8179039e02300e680c900aa013403600f600f8013c07f000b00d605c80a6801102a4015c0ba0175⟩, ⟨0x1bd7d646a6f42408f0438184018008,6,0x5280a3002403d00258174⟩, ⟨0x1bd7d7a6b1c18c0b80530280132096047022010e0650120060018008,9,0x4e004001980ae02bc00b40750011⟩, ⟨0x6f5f591a9bd0903c01c008f043819405a029,9,0xb903a607400bc01760008004400a8157⟩, ⟨0x1bd7d1f09601e00c005c026410e0680328120080018,39,0x2a4061006d014e02fc06c8085020207500ea81d201ec015403e004d009e05e00bb008d0218001000a800b002205480ab8179039e015c0ba017500d801ac0b9014d01fc02300e680c9⟩]
def os : List (Nat × Nat) := [(412,0x1a9dd1f04001e20e106c03541900b504381a0080018), (413,0x35eb9e612e89204521f40da03e01e20d406802e016a0a0044021c0c005502680d0052024), (414,0x6a7747c10007883841b00d406002d41500870340180048018), (415,0x353ba3e08003c41c20d806a030016a0870340180080018), (416,0x2000f10640300090040), (417,0x347c25d09403c41b00cd05a828013208e04381a0052018), (418,0x35eba3e07883801b00d006783341800b5050026410e07903400c0052018), (419,0x35ea25c124038018008003c81a00b0029), (420,0x6bd43e01ac0d503c41a00cd05c02d41600ad054828010e070), (421,0x35eba3e124088819e0a804c821c0f2068030814405a029), (422,0x1af5d1f03c41c00cf066830016a0a004c821c1000790340144052018), (423,0x1a9dd1f03c41c00c8060026410e08003c8100052018), (424,0x6a744c825812403c41d00e0066828010e051), (425,0xd4ee8484b010107883a019a0b4050026410e06801c00d4030008), (426,0x353ba3e08083c41900c004c821c080018), (427,0x19e604381e4072019), (428,0xd7a89700f2075030816006a029), (429,0x35ea1f0078834019a0a903e81e40ea070), (430,0x6a743e00f1068033415207903b81d40e004e), (431,0x1a9dd1f04041e20c8060026410e040), (432,0xf10640300090040), (433,0x35ea0f003c819c0b0038), (434,0x1900c003c8120080019), (435,0x679854012805401a00ce038), (436,0x9401c40ce03801b80d4052006), (437,0x1ac9d4de8f81f20f0072834019e0cd064021c0d00670270130070019), (438,0x64030010006802c8120080019), (439,0x6a744c825812404001e00d806202b41400680338180052027), (440,0x353ba3e08003e41e00c8050021c0d006002c8100072019), (441,0xdebe8f81f20f0064021c0d006503000e0052019), (442,0x6f5f47c0f9078032010e0680328180070019), (443,0x32018006802c8120080019), (444,0x37afa3e07c83c01900a90438160070019), (445,0x35eba3e07c83c01900870340160070019), (446,0x6a773cc10007c82e016a0a0033018008a006), (447,0x3201800680330120080019), (448,0x4001f20ec07283841aa0cd05002300c004c), (449,0x6f5f6cf9e608003c81d80e106c03341880a004601c80c004c016808002800c), (450,0x1900c00340120080019), (451,0xc80600120080019), (452,0xd4ee7984b02210fc04001f20f006c03101700b705001a00c8060013808002800c), (453,0x353b9e60db06c82000f905c02dc14009904381940c0045), (454,0x6a773cc25811087e03c01b607c83c016e0a004c821c048014), (455,0x6a744b02210fc04001f20f006c02e016e09d03401900c0027), (456,0xd7a87e02000f906c02e00e2068032811005a029), (457,0xd4ee8f84b00f9078021c080018), (458,0xd4ee8f81f20f0064021c080018), (459,0x1bd7d1f09641e00c804c821c0e2067), (460,0x353ba3e12c03c01ca0e105c828013208e04402000f2067), (461,0x640300090040), (462,0xd7ae8484ba22911183601920b705802801100870320180052027), (463,0x37afaf5d1f09601e00c9054028013208702000c0052018), (464,0x6b23537a120b803c011e087038819405a029), (465,0x6b2342425d11488842e012807803601a00c005c02c013209604381c40d00650240100060018), (466,0x37afa3e12c03c01c20c005c026410e0680328120080018), (467,0x1bd7d646a6f42408f0438184018008), (468,0x1bd7d7a6b1c18c0b80530280132096047022010e0650120060018008), (469,0x6f5f591a9bd0903c01c008f043819405a029), (470,0x1bd7d1f09601e00c005c026410e0680328120080018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 412 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1d10e086da3641ab8d1063831a18c0c5861a30c1778b985a42c91628af857a2841418a084ec23a11c08dc46821710588183e01e50ec87283861bd0dc858c2b210007503a41c60e106002d012004602280cc0640310180094046022010007c03c0110070034010006 else (if page<2 then 0x48724351b68c8454222110c85f4062014ff67d23dd1eccf267903c61dcced471f3891c38d986cb3591a90ccc66232498c4c58620309183cbfc5fc2f997c8be25ee2e89730b4e5a42c29520a6e52b29514a4a4a52328b143898c45821f10e88484142038f6c7a43a9 else 0x6e9b71db62dae6c8b60dac8d616a0b4eda60d1a68133f99decee6733395982ca264db1f98f6c5b628b14189ec4b625305d822beb5f3af6979abcc5e12e69726b875b72db56d6b655b1ad6d544aa054f2a694009c04d6262d2fe97e4bea5f12f69794a5a51127691b)) else (if page<5 then (if page<4 then 0x88543f21f50ee87443861bb0cc85cc2e21590aa854c2a214d0a2850421a10107c83d41a20cf06280fc07a02b0108063ff1fa2fcc7df3ef1f3af967ca3e2df12f807bf3d49ea2f3c77ebb95dc2eb57513a7dd2ee96744b9f1cf6e767353999caae2470ab7d9bdcdd9 else 0xaa6552ea59507a80534293747da3851828a9452a2150ca86342ea16d06282340ca02cfa27c33dd9eb4f3e74739b9ca4e2a6fb35b9abcd5a6252ff9724b7e5b12d095e4ae657129492e48be3b51bf8d8c6be3091778b3450627912e896c4b2257119887443621910b) else (if page<6 then 0xbf65fa2fcf7e6bf2df92fc37e0befdf7afb17d6be65f2af897bdbdd5ec6f59795bc95e46ec7759b98dcb2e4d722b8edc5ee21702b80dc02dff6feb7edbaadb76dab6b5aa6d1766fb2658aec31602afe57c6be15e6adad6d2b635a6acfd666af3567aadd546aa154d else 0xccfe67b33b99bccce65f32398bcc365d32e796fcaa64cf24d8fdc75e34b1998bdc5ae2bf15b8a1c4ce1c30bb837))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 384) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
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
theorem origin2Pg384 : ∀ k : Fin 1, 6172 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6226 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (384+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 385) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg385 : ∀ k : Fin 4, 6226 ≤ seedRef (385+k.val) ∧ seedRef (385+k.val) < 6310 ∧ seedMask (385+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (385+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 385 ≤ i) (hi : i < 389) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg385 ⟨i-385,by omega⟩
  rw [show 385+(i-385)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg389 : ∀ k : Fin 6, 6310 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 6378 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (389+k.val)-6310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 395) : 6310 ≤ seedRef (i) ∧ seedRef (i) < 6378 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6310) := by
  have h := origin4Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6310 ≤ i) (hi : i < 6378) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6310) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6310+(i-6310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg395 : ∀ k : Fin 2, 6378 ≤ seedRef (395+k.val) ∧ seedRef (395+k.val) < 6434 ∧ seedMask (395+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (395+k.val)-6378) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 395 ≤ i) (hi : i < 397) : 6378 ≤ seedRef (i) ∧ seedRef (i) < 6434 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6378) := by
  have h := origin5Pg395 ⟨i-395,by omega⟩
  rw [show 395+(i-395)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6378 ≤ i) (hi : i < 6434) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-6378) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 6378+(i-6378)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt5 (i-6378) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg397 : ∀ k : Fin 3, 6434 ≤ seedRef (397+k.val) ∧ seedRef (397+k.val) < 6492 ∧ seedMask (397+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (397+k.val)-6434) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 397 ≤ i) (hi : i < 400) : 6434 ≤ seedRef (i) ∧ seedRef (i) < 6492 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6434) := by
  have h := origin6Pg397 ⟨i-397,by omega⟩
  rw [show 397+(i-397)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6434 ≤ i) (hi : i < 6492) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-6434) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 6434+(i-6434)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-6434) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg400 : ∀ k : Fin 12, 6492 ≤ seedRef (400+k.val) ∧ seedRef (400+k.val) < 6560 ∧ seedMask (400+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (400+k.val)-6492) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 400 ≤ i) (hi : i < 412) : 6492 ≤ seedRef (i) ∧ seedRef (i) < 6560 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6492) := by
  have h := origin7Pg400 ⟨i-400,by omega⟩
  rw [show 400+(i-400)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6492 ≤ i) (hi : i < 6560) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6492) := by
  simpa only [show 6492+(i-6492)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6492) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6560, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs389 : i < 389
  · by_cases hs384 : i < 384
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs385 : i < 385
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs397 : i < 397
    · by_cases hs395 : i < 395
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
    · by_cases hs400 : i < 400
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
theorem osLen : os.length = 59 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 59, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<59) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<59) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8]
  by_cases h : i<6560
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6560 < 59 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6560) hj
    change Sat f (wantedMask (i-6560))
    rw [q]
    exact outGood f good _ hj
