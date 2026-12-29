import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0x13401a006, 0xe806402a006, 0x11402a006, 0x3280b404a006, 0x32813408a006, 0x13c01e007, 0x2b807c02e007, 0x10e007, 0x6f5c0a00300100038018008, 0x6f5c10c0500208038018008, 0xdeb813c09a030010007c018008, 0x6f5c0e204f0178080018008, 0xdeb897410c0800280104070008, 0x32009, 0x26010c009, 0x112009, 0xa603300d8050026812808800c, 0xa603300d805c028013408800c, 0xa603300fa065030813408800c, 0x13403a00d, 0x4200d, 0x13405a00d, 0x6f5c0bc03e010007c02c00e, 0xa703380dc05e028013c08c00e, 0x6a742980cc036017008800f, 0x37813c09600f, 0x5802980e0066021810006c030813c09a00f, 0x11e00f, 0x46013005701c0080032014, 0x92023005701c0080032014, 0x6f5c0fa04d016808003a014, 0x2c80e4032015, 0x17403a015, 0x12a015, 0x26010c018, 0x6601b00a004c824c110018, 0xcc036014009904b0250110018, 0x6630130018, 0x384142018, 0x492018, 0x6d9c18007102080dc03e019, 0x184042019, 0x218042019, 0x3c81640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0x35921c8074039c1a00c904401e40b2019, 0x5c826412a019, 0x920132019, 0x21803c01c, 0x3e810407a01d, 0x2080fc06e01f, 0x25c12405001c00c0040010405a020, 0xd20850018008003e80e006a020, 0x50018008002080f0070020, 0x490140060021810007f0300104070020, 0xb0038010006102f01700a0020, 0x218082021, 0x142021, 0x4b2028, 0xd2081c40d2029, 0x19e705702b005c02c, 0x7882c405c02c, 0x4ba02c, 0x1c406202d, 0x1b67cc68500180080039010407002d, 0xa603300ca05c028013408802d, 0x5c010007103701a009a02d, 0x3881b409a02d, 0x3881bc09e02f, 0x7881c40de031, 0x5e00fa07903b01c40ca038, 0x9240b2039, 0x172039, 0x1a4107c82e4132040, 0x7002000c105f02f0140040, 0x6904180040, 0x1b6704081c80e2041, 0x960182041, 0x18a045, 0x18e047, 0x6904190048, 0xd2083c41d2048, 0x19604b, 0x3601aa0cd064823c10e04c, 0x1d80e806e03601aa0cd064823011004c, 0x7301b80d0066831011604c, 0x11083b01a00ce066831011804c, 0x7301e20dc066831015a04c, 0x7301ca0cd065032415a04c, 0x6a7419804c, 0x1c40a204d, 0x3881b40ca04d, 0x12405c01e208003881b80d004d, 0x33411a04d, 0x96419a04d, 0x97019a04d, 0xa8419a04d, 0x1dc0e806c033c1940c9063023811004e, 0xe703b81a00cf065031811c04e, 0x10e83781a00cf066031811c04e, 0x6a7419c04e, 0x35ea0f004001c40d004f, 0x6bd44b017007c03c00d004f, 0x3f81c40de04f, 0x5c01e008003881b00d0050, 0x2e00ef07682000e2050, 0x1af512c03e01e0050, 0x1c40c2051, 0x1ac70e403c41d00d8064821c0ac054, 0x1aa055, 0x6b241ac056, 0x3c81dc0b2057, 0x1ae057, 0x510218100058, 0x1ba05d, 0x1be05f, 0x35eba3f11087802000d8068033410e060, 0xf004001fa0e106a8340132060, 0xd7a87802000d706a8340140060, 0xf004001c20de06a8340140060, 0xf004001c20dc06c0340140060, 0x26412e0920180060, 0x1e00e404001d00e106a8334192060, 0x7802000e106f03701b0060, 0x6bd41c0060, 0x36ce0f204081c80e2061, 0x36160e9070832410e061, 0x6f5c4620e0068028011c061, 0x9601c2061, 0x9741c2061, 0x6bd41c8064, 0x6bd41cc066, 0x3617a41d1f83e00e2069, 0x1d2069, 0x1da06d, 0x1a9d0e7039c1a00ca04381fc0e206f, 0x7882040e206f, 0x1de06f, 0xd7a83e0102071, 0xa801e2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0x3482073, 0x1b0bd2083e01e4078, 0x6d9c1f0078, 0x6bd40fc07c, 0x6bd41fc07e, 0xd7a83e01e0081, 0x4620d806802e01600a20500264110086, 0x2210510248114086, 0x2310510248114086, 0xcc60248114086, 0x32c0d605b027812e086, 0x110828813a086, 0x10e828813e086, 0x324112087, 0x116087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x33c11e087, 0x126087, 0x1108278138087, 0x1140304142087, 0x5421c908003c41ca0d0064830415a087, 0x67832418e087, 0x6b832418e087, 0x6bd43900e806c0334192087, 0x8881d00e706a8340192087, 0x4620d00580280116088, 0x7201b00d00648318188088, 0x7201d00d80680324188088, 0x11103a01c80d0066032418c088, 0x11803a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x7201d00e706c033c192088, 0x11e089, 0x324132089, 0x142089, 0x64831c18a089, 0x970192089, 0x21d04f027012408a, 0x231070828412408a, 0x22207403601a00c9063028812408a, 0x11e08b, 0x19608b, 0xe603b01b80d0066832818808c, 0x33413a08d, 0x14208d, 0x16208f, 0x7201f20f106c032418c08f, 0x12a093, 0x12e093, 0x3a80dc06c0354188093, 0x1a6093, 0x88c1fa0dc056828013a094, 0x7501b80d806a8348188094, 0x7501e80d806a8348188094, 0xea03701b00d50690334192094, 0x19405a0270130095, 0x19407a8270130095, 0x6a8274132095, 0x7a835418a095, 0x7581ec0d806b834818c096, 0x25c07002e4132097, 0x22107a03701b00d506202d0138098, 0x6e01800b905b02d0150098, 0x492098, 0x6bd4142099, 0x7c82e416a099, 0x7c82e416e099, 0x7c8304172099, 0x7201f20e80680324188099, 0x3900f9078832418c099, 0x663413c09c, 0x7e83741aa09d, 0x70837c19e09f, 0xf004001c20de06e03601a00a0, 0x12e87802000e106e03601a00a0, 0x1620a1, 0x3841820a1, 0x34820a3, 0x8841e80ec07403941880a4, 0x4900e507003001520a5, 0x22110e83f01e20e8073835c18c0a6, 0x4b20a8, 0xd7a83a41920a9, 0x3d80fc07683901980ac, 0x4ba0ac, 0x3c41620ad, 0x4921c0080030416a0ad, 0x76839419a0ad, 0x7883b41ca0ad, 0xf804001e20ee07603a01a00b0, 0xdb389201e20b1, 0x3e80fc07c03d41c80b4, 0x7c83d41aa0b5, 0x7e02000f907b03a01b00b5, 0x7c83dc1720b7, 0x6bd43f010007c83541920b8, 0x9741da0bd, 0x3fc1be0bf, 0x3900e806c032418c0c4, 0x9703900e806c03401920c4, 0x7501e80dc06c03541a40c4, 0x8841e80dc06c03581aa0c4, 0x6a83341920c5, 0x7283541920c5, 0x7a83741aa0c5, 0x7201d00e106a83341920c6, 0x6b833c1920c7, 0x73833c1920c7, 0x73835c1920c7, 0x7b835c1a60c7, 0x3dc1ce0c7, 0x7201d00d706a833c19a0c9, 0x3841a20c9, 0x3c41a20c9, 0xd7a83e41d20c9, 0x7281980cb, 0x72819c0cb, 0x7083741aa0cd, 0x7e83741aa0cd, 0xa844901f008003b81d00cd, 0x7f83841be0cf, 0x7883bc1ce0cf, 0x7f83c41de0cf, 0x7481ac0d3, 0x7b837c1ae0d3, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x1af507c83dc1ea0d5, 0x7e83e41ea0d5, 0x7c83dc1ce0d7, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x3fc1de0df, 0x3fc1ee0df, 0x6bd41cc0e4, 0x3d41da0e5, 0x35ea0f3, 0xd85e9041fc0fc, 0x37ae119, 0x37ae141, 0x37ae14d, 0x37ae14f, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x43a197, 0x462199, 0x4621b9, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4421cb, 0x4461cb, 0x4601cb, 0x4421cd, 0x4601cd, 0x43a1cf, 0x4461cf, 0x4521cf, 0x4601cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4421ed, 0x4461f1, 0x4421f5, 0x4501f9, 0x4581f9, 0x4601f9, 0xa844b8248, 0xa844ba249, 0x542259, 0x542265, 0x34839e6, 0x34259e7, 0x347da13, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0xd20e8fc1fa0f806601c40dc02d, 0x11083b01d00e506a831016a0ad, 0x6002180f2039, 0x5b02d006c034, 0x3482049, 0x34821e007f83601a00cc04301f40f206502b814008802d, 0xd2084001aa070, 0xd2083641aa071, 0x1a4107c83801b00d5068026410e018, 0x1a4108003801ac0d5, 0x69042000e006a8340170069, 0x1a4108003c01c00d5, 0xd2088c43a80e506c035412808a04302000c2019, 0xd2087242000f1072823c10e0710280134058020]
def ts : List Step := [⟨0x69042000e5070035409a02c,38,0x180160012c058405f80ba010204dc096012901ea03e40a700df02b601b403f811a02a602400298103016c01480ac002a005001f806900d1028a0100046815f02b405480a8014d⟩, ⟨0x1a4112e08c43ac0e707003601ae0d004c8218100019,27,0x44c0668091018803380168098012c01cc06f8151029e053008d00b601fc01480ac00ba017e0204069007e02a405400a6814e⟩, ⟨0x3482100070035419802c,55,0x31401f00d90018032c0710066000202dc04f80a00142028800400a302c602e809c0081025004a405780ae016003f808c016201a400a800700d1005002d80a28040029c05240ad807f00fc04680a9815202a002400ae8053020601480ac008d02be056802d814d⟩, ⟨0x69042000e40700354198087,46,0x8a811202260550044808e011e04140a10013025c04cc0958005015401b80040090023c05380a7814c029605280a4811a02a601bc0ad815a00fc01c80ae80530206057c0290158002c059002d8084023005480a8014d⟩, ⟨0xe483b81a00cf066031811c04e,6,0x320105026404b40940129⟩, ⟨0x69042000e4070035419800f,41,0x6400a804d4008808100a002d007a00b002cc042c033001b02ca03f808c011e024005380ad806d00fe01f808d015302a40540048015d00a6040c0af805202b00058022816402b4016c0a6801c⟩, ⟨0x69042000e006a833010c019,55,0x3d803a010e0072045403a814200ca04dc0958128025203d008800fc01220198016801b00e6037c08f012002a2053c0a6015b00fe04680a9809002ba014c081815f008a007007c816700120038020806d02b4053800b016400b600a803f015202a005340290158⟩, ⟨0x34821000700354198019,72,0x1a0038407800e0022a04400af00860088022c075815501d4039801a804d01a2029406900dd028402040930140025604b009480b9015001b8051809e02d003e40b3801c001200a800700df023a04840a70151029e05300a5814a029201bc0ad806d00fe01f808d015302a40540048007202ba014c081815f00a40560020815a002c059002d814d⟩, ⟨0x34821000700354198087,55,0x108013004a02b805780430044011603ac0a0004d01d402e40530165015001b8051809e01be0474090814e02a2053c0a6014b02940524037815b00fe01f808d009000e40574029810300a4056002d816401d8054c0a90150029a03980a2802802d202340af815a⟩, ⟨0x1c906c03401600a2050022010c018,10,0x1200b70156049404e009b025804a00948023⟩, ⟨0x1a4108003801aa0cc,26,0x8c00f901fc02b4058016b01660348011816a01d800a00b480df02a605480a8014d02b605680ae80530206057c0290158⟩, ⟨0x34821c807403801b00d706a834019a04c,22,0x2d0106026204bc040811801cc02d005900fe01ea040405680f4029c01f80a90150029a03e00290158⟩, ⟨0x69043920e006c035c1aa0d0062028010c080,35,0x33407f0111023002440638160005a031006100c102d6026005f80ba016402040a70151029e053008d005202b001f80a90150029a04b009b8129027004a003980df⟩, ⟨0x1a4108003801aa0a1,43,0x46c086010800b0016403580e60212051406880d2017c04840a70151029e0530036807f00fc04680a9815202a0053404800f8026004a40a0012a02da0188046816c02060148029815f02b005740ad815a⟩, ⟨0xd2084001c00d5,27,0x1540b7008102de04b00b680f800c405b0046810300a6057c0ae807f00fc0538048011a02a605480a8014d00a405600ad815a⟩, ⟨0x34822a10e484001aa0cd,28,0x13001d802b808200c4051c06f815202a005340a5814a029204080960130027604a806181370252041c0b800f800a405600ad815a⟩, ⟨0x34821c9080035419a04c,52,0x17a029002b00da011001980350067007a00f003f806d0100020806d809d00ec02e004c005701be0240090814e02a2053c0a6014b0294052408d015302a405400a68102025804c009d812a018604dc094810702e003e0029015802b602340b8815a⟩, ⟨0x1a410e484001aa0cd,39,0x34027004d001e012806f00d200ec03c406e008200d80170030806002e402340b88142027604ac0950129029c02400a5814a0292054c0a90150029a056c0ad010200a405600838170⟩, ⟨0x3482100078035419a04d,45,0xc80194043407b80fe023003a405e00bb0132030c06c01360260048c09b809c013604e409d00a901f601f006b010401cc0208036005f00b8018403000df02a405400a6815b02b4040807c005202b0041c0b80173⟩, ⟨0x4420dc06c03541a00cd062028810c04c,5,0x9700ae030c0980137⟩, ⟨0x69042000f006a833410c060,40,0x128042801c006602ac01340688068012a024807180de01a400ec08200e4010e01e803e807c023a04840a7015302a405400a68173027405d40ba010701f004080b8005202b0056c0ad00df⟩, ⟨0x34821c80708360188061,11,0x39007a80e3010602080a90150029a04080290158⟩, ⟨0x1a4108003c01aa0cd,25,0x6600d0038c053810401c8021c05600a9013a05d8090814e02a405400a6810202ee05cc07c005202b005c00ad815a⟩, ⟨0xd2084001aa0cd,22,0x9d017500c401f0054808d00a605e00bb8173020e03e006f815202a005340ad815a020405c00290158⟩, ⟨0x34820f8063822410c071,17,0xfe00e00214016002e00e6023004900df02a605480a8014d004602cc0290158⟩, ⟨0x69044420f906e03601aa0c706202d0138098,15,0x3f808c010d0220031806780c902a405400a6805202b004dc0918136⟩, ⟨0x69042000f907883701aa0c70620280130086,23,0x3fc07b00f701de03b80bd8143013604dc09e813a00f4037c0ad810200a4014c0ac0082028e02340ad0170⟩, ⟨0x1a4108003fc1f20f106b835418e0a0,21,0x1150220050c08c013d022803f803c015202a005340ad810200a4014c0ac0082028e02340ad0170⟩, ⟨0x1a4112407842000f906b035418e0c4022808003200f,27,0x3f408c00660220001806380030044007802500f1021a050c09b0137027a04e808e014e02a401480ac015b02b401c00a8014d⟩, ⟨0x69043901000788354188086,55,0x7c0018032000c002c033010a00f205f80be808f02360048087807402f805e8004802b008a00580208023028c010005980b4002003d405680f4012004780a70151029e053008d015302a405400ad810200a4017002d8179029a014c0ac0082028e02340ad0170⟩, ⟨0x34821e008003e41e20d50638314140086,71,0x55c01b003401a6035402580d4012c005c02480d1007e01cc0038145008c022801901440080006000a0001002a023c08a80430032004803a810f01f401d003c807a01be024008e811e023e053808d015302b6040802e00530104051c046817000a00174042015a00b605e402880b5020001c007f006601fa046007c805202b005480a8014d⟩, ⟨0x34822a1070828410c071032813c09a044,28,0x10003000a002c00800398040001a013803d804d001e034401380de01a4053806f809002a605480a8014d00b805200410147⟩, ⟨0xdeb8a8419809804301c40ca0570278134088038,16,0x64002c0108043002c010400e804000560514011800f01a2047008f005c⟩, ⟨0xd2084001f20f106a831c18a086,58,0x14803202ae00cc0128036006e00e8027009a01aa012c06a0182011e0448066004a022a03bc0788143024a0270092013d027c04e40c0018100cc01c008000fd01fc02d406f8090023a053808d015302b605c002d817900a602340ad00500108046007c805202b005480a8014d⟩, ⟨0x6f5c10c0650278134088030016806401e008,8,0x80020032000c002c0158016⟩, ⟨0x690439010007c83c41aa086,48,0x21601900330184026804f003d005400e800240088043002c01040158040004602d805a001001ae03000580183023c05380ad810200b8014c0410147011a05c0028011800ba021007c817f00a405600a9015002b4016c0bc814d⟩, ⟨0x69043901000788354130086,62,0x3200660268006802a013c0012004403c001600e002d405a00b2008e022c020002c005e00ac02f01450046003c068811e02420538081005c00a602080a3808d02e0014008c005d010803e40bf805202b0016c0bc809202a602180a5814a029205440a7814c00e602300c2815202a005340ad00df⟩, ⟨0x34821c808003c41aa086,58,0x4b004a027c01200ac8093012801a4020007100bc051407600700050019807f002f016202c005980d2030c01cc043008c0124061408c008401f201400bf80df024204880a70151029e05300a5814a0292054c0a9015002b604080b8005200b8016c0bc814d00a60560046815a⟩, ⟨0x69042000f106a8314132086,50,0x16002800e60514046009200800454021811701f401d0038011b00f201e803c007701a4037c08f014e02a2053c0a6015302b6040802e005b02f2014c0410147011a05680b8013b02540508095818700a0021007c805202b005480a8014d⟩, ⟨0x3482100078835418a086,48,0xc6042c07e80b400cc01e80c2001c00e8002402180160082010001581450046003c06881880230021007c8050023c05380a9015002b60408029005c00b6053402981580104051c046815a02e004ec0950105025a04a40c38179⟩, ⟨0xd2089743f010006a830010c008,23,0x244078815600940034027004d029c02400a8814f029804680a9815202a001480ac005c00b605e40a6815a⟩, ⟨0x34821000788354130086,41,0xf2009803ac07981160236043c03c807a01bc013c0c5014501d8003c0688151029e05300a9815202a005340ad810200a4014c0ac0082028e02340ad0170024e04b009d8140025405080958187⟩, ⟨0xa844ba1c907883601a00a20500264110086,5,0x16b0062039c0a300e6⟩, ⟨0x9243e81c008003f01ea0e406082e415a099,3,0x3b407400d5⟩, ⟨0x34821000788354160086,71,0x55c06980d400520244019002c006600d80398037009c01340c680e50232031c018004a01d6025808e814e02f2014c09b813f0282049c09601400312023c0a9811a012001c00868078026c04a408b011b00ee05440a7814c00f202080a3813b025400ac0140145031802cc069015202a005340c58187020405c0029015802b6037c046815a⟩]
def os : List (Nat × Nat) := [(354,0x69042000e5070035409a02c), (355,0x1a4112e08c43ac0e707003601ae0d004c8218100019), (356,0x3482100070035419802c), (357,0x69042000e40700354198087), (358,0xe483b81a00cf066031811c04e), (359,0x69042000e4070035419800f), (360,0x69042000e006a833010c019), (361,0x34821000700354198019), (362,0x34821000700354198087), (363,0x1c906c03401600a2050022010c018), (364,0x1a4108003801aa0cc), (365,0x34821c807403801b00d706a834019a04c), (366,0x69043920e006c035c1aa0d0062028010c080), (367,0x1a4108003801aa0a1), (368,0xd2084001c00d5), (369,0x34822a10e484001aa0cd), (370,0x34821c9080035419a04c), (371,0x1a410e484001aa0cd), (372,0x3482100078035419a04d), (373,0x4420dc06c03541a00cd062028810c04c), (374,0x69042000f006a833410c060), (375,0x34821c80708360188061), (376,0x1a4108003c01aa0cd), (377,0xd2084001aa0cd), (378,0x34820f8063822410c071), (379,0x69044420f906e03601aa0c706202d0138098), (380,0x69042000f907883701aa0c70620280130086), (381,0x1a4108003fc1f20f106b835418e0a0), (382,0x1a4112407842000f906b035418e0c4022808003200f), (383,0x69043901000788354188086), (384,0x34821e008003e41e20d50638314140086), (385,0x34822a1070828410c071032813c09a044), (386,0xdeb8a8419809804301c40ca0570278134088038), (387,0xd2084001f20f106a831c18a086), (388,0x6f5c10c0650278134088030016806401e008), (389,0x690439010007c83c41aa086), (390,0x69043901000788354130086), (391,0x34821c808003c41aa086), (392,0x69042000f106a8314132086), (393,0x3482100078835418a086), (394,0xd2089743f010006a830010c008), (395,0x34821000788354130086), (396,0xa844ba1c907883601a00a20500264110086), (397,0x9243e81c008003f01ea0e406082e415a099), (398,0x34821000788354160086)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 354 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x35f9af0d2e5d628093ac9a24aa250925491045620d8f947c63da1e30f147863be19b8cd86383031800bdc5b62d815088ac42620a0e606f03761ad0d3068c33016d0ab04fc26a132091848023a0e3070035419e0a804e026412a08a03181680820320118070022006 else (if page<2 then 0x6e2b6c1b50da46cfb621b0ad846b1b549a34d14674b3819b4cd5667b2918e4c6a632b155872c3761a3091828c11602af717b4bd95e72f0d77abb55d4ae6572ab7c5baadb56c6b375612b0153ca8051ea8153c09c84d0a4912328fb3f81f34e787383949c4ce046f7 else 0x8e546223091778b3c58a2c115f8ac45522a314a8a4c50627d13989bc4da26913087d43aa1d30e086fc35a1750ac840c1fe0f707983bc15a0a9015809c02a0070027ff3fddfe6fea7f03f39f8ef9c7c7be39f1af797643b01d7cebc74bba39cbee3c6feb7f1bd8dea)) else (if page<4 then 0xa7b53ba9d94eba73d38e9a94d0a63d31a9894c3a5352728d745ca27d13687942fa1450368133ff9fc4fde7eb3e49da4e4a6eb35f9a84c466113059824bde5b92bc9574aae54f2a394fca064e1267932493a47922190448164071fa8f747b63d31e38f0475a3ab1cb else (if page<5 then 0xbbdddd2ee7772bb8ddc2edf759baa5d3ae9974aba4dd1ee8d742ba05cf6e7973ab9c5cdee6d735b945c62dc36d6b68db26d6b69cb3859aac955f7af0576ab2f58eabc55dead3566ab2557aabb55baad5542a9f53fa9ed4f2a6352ca95d476a3951aa855426a094fd else 0x370bb84dc1eddf6e9b6cdb0ed776a7b34d4f6a3728d8debe1df02f7f7bebdedef2f777babdbded6f697acbd5de9af4979cbcdde6af19788))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6092 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6092 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6092 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6092 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6092 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 20, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 340) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg340 : ∀ k : Fin 1, 6334 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 6395 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (340+k.val)-6334) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 341) : 6334 ≤ seedRef (i) ∧ seedRef (i) < 6395 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-6334) := by
  have h := origin5Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6334 ≤ i) (hi : i < 6395) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-6334) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6334+(i-6334)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-6334) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg341 : ∀ k : Fin 1, 6455 ≤ seedRef (341+k.val) ∧ seedRef (341+k.val) < 6521 ∧ seedMask (341+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (341+k.val)-6455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 341 ≤ i) (hi : i < 342) : 6455 ≤ seedRef (i) ∧ seedRef (i) < 6521 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6455) := by
  have h := origin7Pg341 ⟨i-341,by omega⟩
  rw [show 341+(i-341)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6455 ≤ i) (hi : i < 6521) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6455+(i-6455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg342 : ∀ k : Fin 2, 6770 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 6840 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (342+k.val)-6770) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 344) : 6770 ≤ seedRef (i) ∧ seedRef (i) < 6840 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-6770) := by
  have h := origin12Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6770 ≤ i) (hi : i < 6840) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-6770) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6770+(i-6770)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-6770) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg344 : ∀ k : Fin 1, 6939 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 6991 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (344+k.val)-6939) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 345) : 6939 ≤ seedRef (i) ∧ seedRef (i) < 6991 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (i)-6939) := by
  have h := origin15Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6939 ≤ i) (hi : i < 6991) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh15) (i-6939) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited16 i (by omega)]
  simpa only [show 6939+(i-6939)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt15 (i-6939) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg345 : ∀ k : Fin 9, 6991 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 7046 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16) (seedRef (345+k.val)-6991) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 354) : 6991 ≤ seedRef (i) ∧ seedRef (i) < 7046 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16) (seedRef (i)-6991) := by
  have h := origin16Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 6991 ≤ i) (hi : i < 7046) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh16) (i-6991) := by
  simpa only [show 6991+(i-6991)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt16 (i-6991) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7046, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State16) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs342 : i < 342
  · by_cases hs340 : i < 340
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs341 : i < 341
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs344 : i < 344
    · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin12Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs345 : i < 345
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh17) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<45) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<45) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State17]
  by_cases h : i<7046
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7046 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7046) hj
    change Sat f (wantedMask (i-7046))
    rw [q]
    exact outGood f good _ hj
