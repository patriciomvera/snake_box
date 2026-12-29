import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8c026007002000c8058028008, 0x8c02600b0038010006402c008, 0x11804c01e40aa0350148080032008, 0x9401a00700300148098048008, 0x16c052009, 0xa2009, 0x9602b00d803001680a804800c, 0xa200d, 0xa703380bc050027812808c00e, 0x11e00f, 0x5500e805c02c01540a4014, 0x2a80d4032015, 0x132850018008002080a4040015, 0x3b80fc06e017, 0x4c02180b6018, 0xcc03601700a004c8258110018, 0x492018, 0xa0030010004101b80bc040019, 0x104042019, 0x2080e406a019, 0x5580f205e02b814806e019, 0x9602800790388104078019, 0x3c81640aa019, 0x58010007903881840b6019, 0x5801c008003c81840b6019, 0x6c82e4132019, 0x1a6c01d008803c01c, 0xcdd021803c01c, 0x337998d04f027003c01c, 0x337998d060828403c01c, 0xb601d, 0xb601f, 0x50018004101f00f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x5801c0079030816c0a0020, 0xa2021, 0x146023, 0x3280b4052025, 0x3280d4052025, 0x5680f405a025, 0x5a80f406a025, 0x3780fc05e027, 0x2a00b6028, 0xd402e01600a90530290110028, 0xcf466ec150028, 0xcf466ec162028, 0x4b2028, 0x2080e406a029, 0x150096015c0710288104072029, 0x4b80c00300104072029, 0x3c8104072029, 0x36cc0a303881a80d2029, 0x7482e4152029, 0x3780fc05e02b, 0xd602f01600ad055029011802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x2080f406a02d, 0xcc05181c40b602d, 0xa804fc26412c092009802e, 0x2b80b602e, 0x68533ce1ae07702f814602e, 0x6b81dc0be05782a814c02e, 0xd0a679c15c02e, 0x2080fc06e02f, 0x3881bc0ce02f, 0x17007803841b80d806b834019e0c906202200e206c034018009c030, 0xb803c010007103601a00a0030, 0xb803c010007103701b00d0030, 0xa800e2031, 0x2d00b6034, 0xda02f01700b50590290128034, 0x1b408083f41700b505902b4148034, 0xda03d01780b805a82c8148034, 0x1a40d0986d01aa0bc05c02c8148034, 0x4ca034, 0x3c8104072035, 0x5a81d407a035, 0x3c81d40aa035, 0xd20684c16c036, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x172039, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0x17a03d, 0x17e03f, 0xd3703000b6040, 0x26412e09200c0040, 0x15005c00f207103601a009a041, 0x4081c40c2041, 0x4081e40e2041, 0x808304172041, 0x960182041, 0x6b2353614e06701b80b6046, 0x18e047, 0x1a9cd368320184048, 0xb604b, 0x2a013f09904b0248118834019e0cd054828011004c, 0xd646a6c19804c, 0x1c40a204d, 0xd646a6c19c04e, 0x4fe04e, 0x1c40a204f, 0x1c40c2051, 0xb6053, 0xd7a6b1c1a8054, 0xd7a6b741ac056, 0xba05b, 0xbe05b, 0x1b930f004001b00d5068028c0c005b, 0x33760ea07303800c005b, 0xd605b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6838414205b, 0x1b93080838418205b, 0x1b605b, 0x1b9308083e41c205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x1c908003c81d40e106d03601a00cd05d028c140060, 0x26412e0920180060, 0x4081e40e2061, 0x9601c2061, 0x36cc0ea05181a80cc064, 0x3c81c40d2065, 0x3c81c40d2067, 0x1b6407503981c806a, 0x1de06f, 0x3729b6507903c00e4070, 0x1b9307c01f80f8078, 0x146087, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x4001d00e106f03601aa0d00668324140088, 0xd403e41920b805802a4146088, 0x7201b00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x11083841b40cd05d02d415a0a004f026412408a, 0x14608b, 0x33415a08d, 0x27c12e08f, 0x2bc13e08f, 0x2fc13e08f, 0x33c13e08f, 0x33c15e08f, 0x146093, 0x5a8274132095, 0x492098, 0xdb02f81700b7059029813e099, 0x5c82d4152099, 0x5c82dc152099, 0x6082e4152099, 0x7c82e4152099, 0x708364192099, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6b741760a3, 0x1860a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x4b20a8, 0x2c415a0a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x6082e416e0a9, 0x7c82e416e0a9, 0x7c83041720a9, 0x7c83a41920a9, 0x4ba0ac, 0x1620af, 0x1820b1, 0x4ca0b4, 0x6a83341920c5, 0x6b833c1920c7, 0xe403a01b00d706a833c19a0c9, 0x3841a20c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x7083741aa0cd, 0x70837c1ae0cf, 0x3e80fc07c03d41c80d4, 0x5420f0, 0x4041fa0f5, 0x37ae119, 0x37ae12d, 0x37ae141, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae161, 0x37ae171, 0x37ae179, 0x45a199, 0x4381a9, 0x4401a9, 0x4581a9, 0x4381ad, 0x4521ad, 0x4581ad, 0x43a1af, 0x4401af, 0x4521af, 0x4581af, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4521c9, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4421f5, 0xa804b8258, 0x33d19bd, 0x34259e7, 0x34299e9, 0x3481a15, 0x3729a6f, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0xdc983e00f005b, 0x3c414605b, 0x1720a9051826410205b, 0x7802000d8066828c0c005b, 0x28c0b6049, 0x70028c0b6041, 0xf906c82e414605b, 0x54028c0b6038, 0x33418a0a303c816c06a019, 0x28c0da05b]
def ts : List Step := [⟨0x6082e414609803c816c082019,74,0x638068011e0198035006d00b8011400100350068001006280c3005e017c00900f700c0017803f0077019603480238089010e02b003980ad015c02bc03a00c901e6018c07b001a004a02a807780f101f6007400f801e016003a407580ec009002d8037001400a202e007c805400ac02a402b80ed00fe03a803e00d0015601e80360070016203c0077007d⟩, ⟨0x8003a01b00d706a834014608003c81a00b6019,42,0x6100e200cc01a0072006700d401c402280170164034406900ab00f403c0077007d008e022404380ac00e602b405700af00fe01d006480f300c603d800d002500ae007c00f00aa01de03c405880fb⟩, ⟨0x9904900e807083601ae0d5060828c0f206802d810006a019,35,0x24807d00e20078039001d007100b6020807e8079018602c803b808901e6021c0560073015a02b8057807f00e8018c07b001a004a015c00f801e015403bc07880b1⟩, ⟨0xe005181e40b6020,23,0x1ac01180720036022c00f801e01a202ac03d00f001dc01f404480f3010e02b003980ad015c02bc03f8074⟩, ⟨0x12c04001c20d706a82c01460a003c816c06a019,53,0x6a001001a0060806200120244047008001f4039804b003c00e202f001d008301d001c003200b200ee02a406700ab00f403c0077007d019202240798087015801cc05680ae015e01fc03a00c3018a018c07b001a004a015c00f801e015403bc07880b1⟩, ⟨0x4900e106a83041720a303c816c080019,58,0x7f0035006800bc080007e011203cc04380ac00e602b405700af00e802f800e80b001d203ac07600bf009002d803c80b2018a018c07b001a004a007c00f00aa01de03c4037001400a202e007c805400ac02a402b80ed00fe03a803e00d0015601e80360070016203c0077007d⟩, ⟨0x2a807902d815406a019,6,0x5000b00a00058037806c⟩, ⟨0xe005181e40b6019,23,0x20800c00720036022c00f801e01a202ac03d00f001dc01f404480f3010e02b003980ad015c02bc03f8074⟩, ⟨0x6a83041720a304c01e40b6019,4,0x20203f004f0103⟩, ⟨0x6002e414609803c816c06a019,51,0x3402980510000013c05a80340008003005f802f010203a001d003b00fc03a803e00cb01a601580548057019203e404f001701a20084011001200bc02240798087015801cc05680ae015e01d002d00ed00fe015006680ab00f403c0077007d⟩, ⟨0x9904b02480b803c00f207103601a008202e,8,0xd201a801e804500b8011c064805e⟩, ⟨0x5181e40d205b,14,0x420086010a01f804480f3010e02b003980ad015c02bc03f8074⟩, ⟨0x3541720a304c01e40b6019,67,0x110034006a008a01b806300c0002800f0028803a016a0204024004d020a005c02f005a02080310038006c01d401f003b80d001a20348055807a00ac02a407800ee00fa03b40238089010e02b003980ad015c02bc03f8074019203cc07d80f900a80278061810300c603d800d002500ae007c00f00aa01de03c40588107⟩, ⟨0x1720a304c01e40b6019,50,0x800d000a0088029004500240178028805a016a02d80240102002c01b4084010701d401f005880cb019a033c06900d3015601e802b00a901e003b803e805701da011c0448087015801cc05680ae015e01fc03a00c901e603ec07c8054⟩, ⟨0x4c82480b805001e00c004001c40d806802080e006a020,8,0x74020401d806b0042011402380c9⟩, ⟨0x26412404001d00d8060028c0c005b01c00dc06a020,61,0x8800c2026c020003e00c4023006e804200b2024c0720020010003d404b00b4007600f005e003a0102029805380770152033406700ab00f403c0077007d011203cc04380ac00e602b405700af00e803e403c00b0018603dc02d00ed00fe018c07b001a004a015c00f801e015403bc07880b1⟩, ⟨0xb905182600b6019,63,0xd0017804501060174035810b00f6004807b8051009002fc02d00b9016e02e805d80f80114042404f007500ec01f8075007c01640348055807a00ac02a407800ee00fa03b40238089010e02b003980ad015c02bc03f8074019203cc03180f60034009402b801f003c02a807780f1016203ec07c8054⟩, ⟨0x5c828c0b6019,71,0x11003400c6018001a8033006e00da011402e00c3002804080838103002e0144024005a01e403d000c80a101400288051810c00e001b0075007c016401dc06780d001a20348055807a00ac02a407800ee00fa03b40238089010e02b003980ad015c02bc03f8074019203cc03180f60034009402b801f003c02a807780f1016203ec07c8054⟩, ⟨0x2e414605b,40,0x4801140850107009002fc02d00f201e8028005100a3001c004008680f900a803b404580b2019a0348055807a01e003b803e80470112021c0560073015a02b8057807f00e8032407980fb⟩, ⟨0x264124030014608003c816c082035,25,0x24008a04280270107019a0348055807a01e003b803e80470112021c0560073015a02b8057807f00e8032407980fb⟩, ⟨0x9904900d806002a4146080034016c082035,56,0xca039801780f50060019803400690214019c035006b0048011403b80cd01a402ac03d00f001dc01f40238089010e02b003980ad015c02bc03f8074019203cc07d80780160030c03180f60034009402b801f003c02a807780f1016201ec045010f00ea01d805900f7⟩, ⟨0x4c824806c03001520a3040016c082035,48,0x1ea00f0072803a01ae020c074002c005c00bc01a011000fc029405300770036022c00f801e01d603b002b00a901e003b803e805701da032404480f3010e02b003980ad015c02bc03f8074021c01ec045010f00ea01d805900f7⟩, ⟨0xa8051816c082035,3,0xc007c802b⟩, ⟨0x6002d414608002d810406a029,59,0x36c06c003f006e00a804b0003007200e002c8029007601600330022004202200338024008c01140180034000801f003f00a5014e0154045807500ec03c405880cd01a402ac03d00ec00ac02a407800ee00fa015c07680470112021c0560073015a02b8057807f00e8032407980fb⟩, ⟨0x60028c13208002d810406a018,64,0x12e023404a000f012c00f006a00bc0074035c06b00e8005800b80178113017e0444008007a012a027005280a600ee006c04580eb01d8015805480f001dc01f407680c9011203cc04380ac00e602b405700af00fe01d008700780160030c05200f700c603d800d002500ae007c00f00aa01de03c40588112⟩, ⟨0x300146099040016c082035,65,0x27000602100150043007e036c06c0037012c01980440067008c011401a0004005e03a001c8038007400ec02c0059004200880098012022801f003f00a5014e0154045807500ec03c405880cd01a402ac03d00ec00ac02a407800ee00fa015c07680470112021c0560073015a02b8057807f00e8032407980fb⟩, ⟨0x60028c13208002d8104058029,74,0x4e801c00920268070008d01b2036801b8058004202580190039007000e803e00a5014e02a003b80cd01d203ac0760056015203b408700780160030c07b806301ec00680128057003e007805500ef00900454012006b00d001a80330067008a00d003f00fb008e032406900ab00f403c0077008901e6021c0560073015a02b8057807f00e801f407880b1⟩, ⟨0x1800b0056828c10005b02080e005a029,68,0x11a037804d803f007c00a8001805900500088010807c00ee0154045807500ec03340760056015203b403c00b0018603dc03180f60034009402b801f003c02a8077800400480220023006800d402580330067008a00d003f00fb008e032406900ab00f403c0077008901e6021c0560073015a02b8057807f00e801f407880b1⟩, ⟨0xc005802b4146099040016c082029,64,0x134023004a00e401c603d403d808a0066045c04b007500ec025404e00b200ee02a403c00b00186029007b806301ec00680128057003e007805500ef00900454035806800d401980338045006801f807d804701920348055807a01e003b804480f3010e02b003980ad015c02bc03f807400fa03c40588116⟩, ⟨0xac05181bc0b603f01780b405200c,25,0x26000c021001b004300fc0330055807a01e003b803e80470112021c0560073015a02b8057807f00e8032407980fb⟩, ⟨0x6002c0146099040016c082029,80,0x194032004800f50096013006a80e501ce037c06d80de01b800fc08c805900b0008801080b3006403a005e011801d401f005280a800ee03340760056015203b408700a401ee018c07b001a004a015c00f801e015403bc0240115000e00900358088008c01980338045006801f807d804701920348055807a01e003b804480f3010e02b003980ad015c02bc03f807400fa03c40588116⟩, ⟨0xc0056028c10005b02080bc05a029,31,0x880190119017803340230007004801ac022803400fc03ec02380c901a402ac03d00f001dc01f404480f3010e02b003980ad015c02bc03f8074⟩, ⟨0x300146099040016c082029,37,0x3101f202cc05a011b008202f408d0116008a00d003e007e01a402ac03d00ec00ac02a407800ee00fa015c07680470112021c0560073015a02b8057807f00e8032407980fb⟩, ⟨0x1800a304c82000b6041,77,0x1100240104028800f0130027c04c8097011a025004b003c01a8038405e003a01ae035406b00e8005800b8016802f0238012008a80a401d401f004a809c014a029805400770036022c06680ab00f403ac0760056015203c0077007d01da032404480f3010e02b003980ad015c02bc03f8074021c01e005800c301ee018c07b001a004a015c00f801e015403bc07880b1⟩, ⟨0x40416a0a302d8104050019,55,0x320025004b009800ec02c001501e401ec075007c015002c806680ab00f4022404380ac00e602b405700af00e803dc01d00bc01d000bc06480f301be039c06b002c014c043803b802d014a00b800d808b003e007807580ec00ac02a407800ee00fa015c076807f⟩]
def os : List (Nat × Nat) := [(252,0x6082e414609803c816c082019), (253,0x8003a01b00d706a834014608003c81a00b6019), (254,0x9904900e807083601ae0d5060828c0f206802d810006a019), (255,0xe005181e40b6020), (256,0x12c04001c20d706a82c01460a003c816c06a019), (257,0x4900e106a83041720a303c816c080019), (258,0x2a807902d815406a019), (259,0xe005181e40b6019), (260,0x6a83041720a304c01e40b6019), (261,0x6002e414609803c816c06a019), (262,0x9904b02480b803c00f207103601a008202e), (263,0x5181e40d205b), (264,0x3541720a304c01e40b6019), (265,0x1720a304c01e40b6019), (266,0x4c82480b805001e00c004001c40d806802080e006a020), (267,0x26412404001d00d8060028c0c005b01c00dc06a020), (268,0xb905182600b6019), (269,0x5c828c0b6019), (270,0x2e414605b), (271,0x264124030014608003c816c082035), (272,0x9904900d806002a4146080034016c082035), (273,0x4c824806c03001520a3040016c082035), (274,0xa8051816c082035), (275,0x6002d414608002d810406a029), (276,0x60028c13208002d810406a018), (277,0x300146099040016c082035), (278,0x60028c13208002d8104058029), (279,0x1800b0056828c10005b02080e005a029), (280,0xc005802b4146099040016c082029), (281,0xac05181bc0b603f01780b405200c), (282,0x6002c0146099040016c082029), (283,0xc0056028c10005b02080bc05a029), (284,0x300146099040016c082029), (285,0x1800a304c82000b6041), (286,0x40416a0a302d8104050019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 252 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<4 then (if page<2 then (if page<1 then 0x3dc9e6cf2c7753a51cf0e747363951c2ce006eb35d1ae0d6e6ad34a1a48d1a67333298d4c0a5fd2f917b4b7455e29c9488a4051d27d133093849a24b924c92047e23e91cc8c045122610d886042a2098f8876636a1b08d4c64c2ec1680a644a424510287e43e41e5 else 0x630b17d8b4c5962a314989ec47621b10187ec3c619b08d842c1a60caf29760ba15bf2d2968ab42574ab81566a8b52a290d44a9ea4f2274938e9be4caa63931697b48823ed1ee8cd45622a510c869433a1890b2853429214507a82c4079ff8fe87ed3e81f0cf7a7bb) else (if page<3 then 0x8be45aa2b113b893c46622f116887443621910788342c215d0ab854c2a214d0a5852428e1450a084f4276139028809404201f00e8013ff9f2af6a7ab3d39e9af4c7a5bcb5e0aef876b3b45d9eeb975c3a99d4aea474137d5afed7b6abb4b1a1ece366eb301964c9b else 0xc4be22b10b884c3de10b065815bfedbe6aa3550aa7d53aa97541a9fd4faa79516a7c537a9bb4dca6d52828e9471a37d19a8cb463a3151828bf45ca2a51468a1442a15d05a7fb3e49eecf427533759aaccfa6652ba9504a4e4ed27393849ae49d22e)) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg192 : ∀ k : Fin 50, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 242) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
  by_cases hh128 : i<128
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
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
theorem origin8Pg242 : ∀ k : Fin 1, 5841 ≤ seedRef (242+k.val) ∧ seedRef (242+k.val) < 5899 ∧ seedMask (242+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (242+k.val)-5841) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 242 ≤ i) (hi : i < 243) : 5841 ≤ seedRef (i) ∧ seedRef (i) < 5899 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5841) := by
  have h := origin8Pg242 ⟨i-242,by omega⟩
  rw [show 242+(i-242)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5841 ≤ i) (hi : i < 5899) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5841) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5841+(i-5841)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5841) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg243 : ∀ k : Fin 1, 6130 ≤ seedRef (243+k.val) ∧ seedRef (243+k.val) < 6163 ∧ seedMask (243+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (243+k.val)-6130) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 243 ≤ i) (hi : i < 244) : 6130 ≤ seedRef (i) ∧ seedRef (i) < 6163 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (i)-6130) := by
  have h := origin15Pg243 ⟨i-243,by omega⟩
  rw [show 243+(i-243)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6130 ≤ i) (hi : i < 6163) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh15) (i-6130) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  simpa only [show 6130+(i-6130)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt15 (i-6130) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg244 : ∀ k : Fin 1, 6163 ≤ seedRef (244+k.val) ∧ seedRef (244+k.val) < 6191 ∧ seedMask (244+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16) (seedRef (244+k.val)-6163) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 244 ≤ i) (hi : i < 245) : 6163 ≤ seedRef (i) ∧ seedRef (i) < 6191 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16) (seedRef (i)-6163) := by
  have h := origin16Pg244 ⟨i-244,by omega⟩
  rw [show 244+(i-244)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 6163 ≤ i) (hi : i < 6191) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh16) (i-6163) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  simpa only [show 6163+(i-6163)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt16 (i-6163) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg245 : ∀ k : Fin 2, 6191 ≤ seedRef (245+k.val) ∧ seedRef (245+k.val) < 6224 ∧ seedMask (245+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh17) (seedRef (245+k.val)-6191) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 245 ≤ i) (hi : i < 247) : 6191 ≤ seedRef (i) ∧ seedRef (i) < 6224 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh17) (seedRef (i)-6191) := by
  have h := origin17Pg245 ⟨i-245,by omega⟩
  rw [show 245+(i-245)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 6191 ≤ i) (hi : i < 6224) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh17) (i-6191) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  simpa only [show 6191+(i-6191)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt17 (i-6191) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Pg247 : ∀ k : Fin 5, 6263 ≤ seedRef (247+k.val) ∧ seedRef (247+k.val) < 6296 ∧ seedMask (247+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh19) (seedRef (247+k.val)-6263) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Eq (i : Nat) (hl : 247 ≤ i) (hi : i < 252) : 6263 ≤ seedRef (i) ∧ seedRef (i) < 6296 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh19) (seedRef (i)-6263) := by
  have h := origin19Pg247 ⟨i-247,by omega⟩
  rw [show 247+(i-247)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Lift (i : Nat) (hl : 6263 ≤ i) (hi : i < 6296) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh19) (i-6263) := by
  simpa only [show 6263+(i-6263)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt19 (i-6263) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6296, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State19) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs244 : i < 244
  · by_cases hs242 : i < 242
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs243 : i < 243
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs245 : i < 245
    · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin16Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs247 : i < 247
      · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin17Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin19Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin19Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 35 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh20) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 35, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh20]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<35) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<35) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State20]
  by_cases h : i<6296
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6296 < 35 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6296) hj
    change Sat f (wantedMask (i-6296))
    rw [q]
    exact outGood f good _ hj
