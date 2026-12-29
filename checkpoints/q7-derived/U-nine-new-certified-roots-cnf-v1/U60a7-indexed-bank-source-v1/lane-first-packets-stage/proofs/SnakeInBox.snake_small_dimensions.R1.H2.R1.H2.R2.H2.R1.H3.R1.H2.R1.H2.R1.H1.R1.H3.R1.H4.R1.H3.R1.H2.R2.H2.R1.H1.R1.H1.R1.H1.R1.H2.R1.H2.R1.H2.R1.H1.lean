import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xa3009002800c004, 0x6a6800c004, 0x10e004, 0x82408802400a0030010005, 0x6f5c0ca04d0120050010005, 0x19ba06601bc0d8068028013c09a0490180080018005, 0x13401a005, 0x37ae04d0248090028005, 0x37ae04401680a4028005, 0xe806402a005, 0x685416803b01c0090032005, 0x37ae04401a80b4032005, 0x1680a404a005, 0x150019404a005, 0x372625c01d80b4052005, 0xa802500a803400e0052005, 0x19e905600ec052005, 0x1bd703601a00ca05902a812405a005, 0xa802500a803380ec070005, 0x1a1507c82e4076005, 0x26812408a005, 0x2a813408a005, 0x290068026812408c005, 0x29006702c0134092005, 0x29006802c0134092005, 0x5200f206502c0140092005, 0xd6305201c20d1034019c092005, 0xd850330098005, 0xd9b6b182980e006a03300d8005, 0xdeb821808c02600b0038010007, 0x1bd7043015c08c0370148038010007, 0x2b806402e007, 0x25c06e01d80bc04c007, 0x1780a404e007, 0x3380a404e007, 0x3380bc04e007, 0x3380dc04e007, 0x27812408e007, 0x33812408e007, 0x8640a00300100038018008, 0x9401a00700300148098048008, 0x9402a00d003801800a404c008, 0x33760a803400e004c008, 0x1a9acdd85200d00580268124076008, 0x34839bb0a401e40d40610278124076008, 0x5200b00500248118088008, 0x5200d00500248118088008, 0x5200d0055028012408c008, 0x5200d0058028012408c008, 0x5200ce05802a8134092008, 0x5200d006502b8134092008, 0x5200d006502c0134092008, 0x5200d006702a813c092008, 0x290110048014009, 0xc30248048014009, 0x198e0248048014009, 0x33760f106182b4098009, 0x361400b, 0x37ac00b, 0x9601b007803001680a804800c, 0x9602b007803001680a804800c, 0x9602b00d803c01800b405400c, 0xa603300d8050026812808800c, 0xcdd00b403c00d, 0x13405a00d, 0x9704420f106e030c05a00d, 0x4b815c03e01780a804c00e, 0x7c02e00f, 0x13c03e00f, 0x17c03e00f, 0x27812c08e00f, 0x3374013, 0x3614013, 0x12a015, 0x5580ec05e02c015c0a4016, 0x6601700a004c82200b2017, 0x98043819c076018, 0xcc03601700a004c8250110018, 0xcc7030c130018, 0x6630130018, 0x6a68130018, 0x7c83541860b50548280132018, 0x26412e0284132018, 0x492018, 0xcdd0218042019, 0x2c8154092019, 0x308164092019, 0x3c8164092019, 0x1a9acdd00e803c01c, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x50018004101f00f0070020, 0x50018008002080f8078020, 0x4c0218082021, 0xcf466ec144022, 0x76023, 0x186023, 0x9602b00d803c01800b4054024, 0xdeb81d00d0065026812405a024, 0x9a02d00e803c01c00d4064024, 0xd0a84d016807903280ec070024, 0x5480a404e025, 0x3280b4052025, 0x3280d4052025, 0x5481a4052025, 0x1a40ca025, 0x14a025, 0x4d80f207601d80dc052026, 0xdeb81d80d006702b813c05e026, 0x4d80ec03e01c00dc064026, 0x3380dc052027, 0x1a40ce027, 0x1bc0ce027, 0x14e027, 0x6a02000f107703a01700af054829805c028, 0x1b93d0a87c03500f907403041520a003800ec068028, 0x45810007883a01a00b805482200e0028, 0x6a01d00b80548298110028, 0x6a01d00b805a82a414c028, 0x66ec150028, 0x4b2028, 0x960062029, 0x3c80e406a029, 0xf905c82a4076029, 0x36cdb0b03501a4092029, 0x3881a4092029, 0x3881a40ca029, 0x3881a40ce029, 0x3c81a40ce029, 0x1b93d20830c0d2029, 0x7482a414e029, 0x7602b, 0x19e705702b005c02c, 0x2000c105e02e015a0a3050023008002c, 0xd4d030815802c, 0xd0a679c15802c, 0x67a415802c, 0x684815802c, 0x4ba02c, 0x97006202d, 0xa603300ca05c028013408802d, 0xb803c00e2068033813c09a02d, 0x36819409a02d, 0x3881b40ca02d, 0xcdd82b807602e, 0x6b81dc0af055029811c02e, 0x70417c0af056029811c02e, 0x1a9a06102e815c02e, 0xa804c8258124033819802e, 0x97015e02f, 0xb803c00fa071034019c09e030, 0x21407803440fc071034019c09e030, 0x82031, 0xa800e2031, 0x76033, 0xda03d01780b805a82c8148034, 0x6854168034, 0xd4d6900168034, 0x4d016806903280ec070035, 0x3c81d40ca035, 0x1a9ad09e6ec16c036, 0x685416c036, 0x3c81dc0ce037, 0x2800c00400104076038, 0x4081e4082039, 0x6d981840c005d021808003a, 0x1b66cf403a810c07103501a409203a, 0xdb367a01d408603501980c803a, 0x1a9ad1f830817403a, 0x7a03b, 0x7e03b, 0xcdd85200d0058027812408e03b, 0x64021809003b, 0x19bb079033809c03b, 0x19e905701b809e03b, 0xdc903500a803b, 0x1fe0c305781c00c203b, 0x19bb07501980c803b, 0x1b92d4d01980c803b, 0x68541f20b905b81a00ce03b, 0x3f01f008003e41d00d8068030c0e003b, 0xdb283c00e003b, 0xe603b, 0xdc983e00f003b, 0x1b93cf4028810c03b, 0x66e810c03b, 0x1b64d4d67a010c03b, 0xd85e7a010c03b, 0x6f5810c03b, 0xcc6827813803b, 0xcc6838414203b, 0x663826c0f9061830417203b, 0x17603b, 0x7c832418603b, 0x6e4818603b, 0x66341d603b, 0x1b93d2084041e203b, 0xcc683f81f803b, 0xdc983f81f803b, 0x6e4b37603b, 0x33cc03b, 0x36ce03b, 0x6f5b72603b, 0x7002000c105f02e0140040, 0x19bb0610300174040, 0x6904180040, 0x15005c00fe071034019c0a0041, 0x1b9307c02040e2041, 0x37ad9ba05c826010c041, 0x974182041, 0x328134092045, 0x1b40ca045, 0x33813c092047, 0xdeb032010c048, 0x6a68190048, 0x14409a049, 0x14409e049, 0x3081640aa049, 0x3c81640aa049, 0x3c81640ae049, 0x3c81840b2049, 0x348207903901a80d2049, 0xcdd83c819804c, 0x14409e04d, 0x3881b40ca04d, 0x7c02000f1074033416004d, 0x4001c20d8061827c0c004e, 0xdeb033810c04e, 0x358c1ce078830c15e04e, 0xd85663419c04e, 0x5c01e008003881a00ce04f, 0x5c01e007103701b00d0050, 0x1a2051, 0x6c281a8054, 0x35340c806182600b2055, 0xd7a6b1c1ac056, 0x6c281ac056, 0x1b2059, 0x1ba05d, 0x6d981d40e607203800d4060, 0x19907883a01c20d806182800e0060, 0x1bd607002e810c060, 0x8003841aa0d00618274132060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x2a012e03e4172060, 0x1a4103901a80cc064, 0x1b9203901a80cc064, 0x1b6605181a80cc064, 0x36cda4105d01a80cc064, 0x37adb92d1f81c80cc064, 0x37ac0f803e01e00cc064, 0x1b40d2065, 0x36cdb3707503980d4066, 0x1b6407503980d4066, 0x1bc0d2067, 0x1dc0d2067, 0x1d2069, 0x18606b, 0x37ac06b, 0x1da06d, 0x1de06f, 0x1bd607903c010c070, 0x4001e20ec064830c152070, 0x38210007883a01c20c305802bc15a070, 0x8003c419e0cd06182bc15a070, 0x9702000f10770324186070, 0xdeb6d941e0070, 0x6e481e0070, 0x542070, 0x4081f40f2071, 0x4081fc0f2071, 0x1bd6dc983e0102071, 0xfa073, 0x1ea075, 0x1ee077, 0x36ca0fe07a835416a078, 0xde06e4c1f0078, 0x1f2079, 0x1bd607f03f00fc07c, 0xde06e4c1f807c, 0x22107a03601aa0a204a0248114086, 0xd4d0308144086, 0x6e48184086, 0x146087, 0x186087, 0x248070835c1860b8050027c132088, 0xd403a01700b00548298148088, 0x2a4132089, 0x18608b, 0x1a208d, 0x33c15e08f, 0x186093, 0x10007c83a01b00d506182e016a094, 0x8b41e80f206e0354188094, 0x6d81ec0b805b82c814c096, 0x492098, 0x3ac0e106b830c13e099, 0x5c82d4152099, 0x7c82e4152099, 0x7c83641aa099, 0x679813c09c, 0x7083741aa09d, 0x70837c1ae09f, 0x30c1820a1, 0x1a20a1, 0x1860a3, 0x1e60a3, 0x6d9b6160a3, 0x5a82b41520a5, 0x5b82bc1520a7, 0x4b20a8, 0x7c82e416e0a9, 0x7c83041720a9, 0x1c807883241860a9, 0x4421f808003f41f20e806c03541860a9, 0x7883a41920a9, 0x7c83c41d20a9, 0x6a81580ab, 0x4ba0ac, 0x7e830417a0ad, 0x1620af, 0x7883bc19e0af, 0x7883bc1ce0af, 0x7f83c41de0af, 0x1e60b3, 0x4ca0b4, 0x7c83d41aa0b5, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x4460fe07e03c81d40ba, 0x1860bb, 0x37ac0bb, 0x6a6b4820c2, 0x18a0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x3841a20c9, 0x3841a20cd, 0x3841a20cf, 0x3c41a20cf, 0x3c41c20d1, 0x3f41da0dd, 0x8083f41f20e1, 0x8083fc1f20e1, 0x1b66d8583a81cc0e4, 0x1d60e7, 0x1e60e7, 0x1fa0eb, 0x1fe0eb, 0x6f5b6160eb, 0x6f5b7260eb, 0x5420f0, 0x1ea0f3, 0x1ee0f3, 0xdeb6e4c1fc0fc, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae141, 0x410149, 0x42a149, 0x430149, 0x37ae149, 0x41214d, 0x37ae14d, 0x37ae14f, 0x410171, 0x428171, 0x430171, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4401a9, 0x4441a9, 0x4521a9, 0x4621a9, 0x4421ab, 0x4621af, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4401c9, 0x4401cf, 0x4601cf, 0x4441d7, 0x4461e1, 0x4461f1, 0x4521f1, 0x4401f9, 0x4601f9, 0xa804b8258, 0x337598f, 0x353598f, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x36c9a41, 0x37ada41, 0x358da9b, 0x3615ac7, 0x37adaf5, 0x36c9b0b, 0x3725b0b, 0x37adb67, 0x37adbc1, 0x23011083e41e20e806c035c1aa0c305c02a4132070, 0x1e80d806a830c1700a004c8250110018, 0x18603a, 0x8003e41b00d706a8340186060, 0x14e06681b80a004f026811808a00e, 0x30c15006803380e005a008, 0x186071, 0x3800c305c02b4140040, 0x74030c01e007, 0x30c142099, 0x74030c15a04c, 0x186039, 0x1c006182e015a040, 0x1860ae, 0x1860790328134092007, 0x64830c15a0a9, 0x30c150065, 0x3a018604e]
def ts : List Step := [⟨0xc3056819409a007,73,0xea0290027c06d014a00e803c00c98191030604240c501880358030009880ce013200ec020008b032801e407700fd00d40208016802e004a06d809f00b8036605440a90153020606580cf019f01540210065016d02de05c00ba80cb021c031405b01ab02b0066c0cc80b90266030c0d80142036400d801c804802ae036006980ad036806d40d3811e⟩, ⟨0x3e41d00c305681a40cc04d,75,0x49c0778115013e007004680b100e803880780191030604240c48188026206c406700990076022c0ca007901fa02080a8815002a802a8042016d02de05dc06280b602b006c00a101b201fc0548065015301b0034c00300490008003408701ab019600d805681b4036a00e40240117002600040db80f7016e040c0cd8199017204cc08f00c3034e06780cf8157⟩, ⟨0xf9074030c0d0065026812405a005,34,0xc9011a029403a8089801100c6023c0910125018a02d80ac019b00920010006810e0356004c0cc80b9026604780770033006c00e4024015702ea032c06181a7⟩, ⟨0x4b80f907403601aa0c30548250048005,31,0x698090811300a40138032000a013a051c0930196033c067c0ab80aa013605bc06580c5016c06ac0ac019b0360004c0cc80b90266047806181a7⟩, ⟨0x1f20e806182b40cc04d,50,0x78804d024206b8078005501d6036807501ba011606e407700330370004c0a8815202a603280ba80b602b00124002000d000206dc0cf019f021c06ac0658036015a06d00da80f7016e040c0cd8199017204cc06181a7023c00e40240157⟩, ⟨0xe806182b40cc04d,55,0x134095812101e202fc02700f000ae03b80160065003202e00dd81b602a205480a98155032c032805d016f02ea02d80ac01b001b00124002000d000206dc0cf019f021c06ac0658036015a06d00da80f7016e040c0cd8199017204cc06181a7023c00e40240157⟩, ⟨0x6182b40cc04d,59,0x47c05f012b024203cc0ae80bf01d4013802980f000ca03b406d805701ba02e00190033027c04080de000d000206dc01b00ad036806d407b815102a4054c0aa8103009000e40cb019e033e055c05b80ca02de05d4065810e018a02d80d581580336066405c8133023c030c0d381b0⟩, ⟨0x1860ad03c81a009a005,44,0x17c03cc0ae80e301d4013807800d501b6015c06e80ee002c005c05681b4002405440a9015302aa040c0cb019e033e055c065016c02ea032c08700c5016c06ac0ac019b033202e4099811e0186069c0d801bd⟩, ⟨0x6181e40b2049,39,0x63c07a818e026004a805f00f302ba02fc075004e01da03c006d805701b803740a8815202a605540818196033c067c0ab80ca018a02d80d581580336066405c8133023c030c0d380ee⟩, ⟨0xc303c81a009a049,14,0xdf802b006c012001c819e033e055c05d011e02ea032c06181a7⟩, ⟨0xe906182b40f204d,29,0x29004401e801a8078027004f406b81c0000206f80308048007206780cf8157017404780b600cb018602d80d581a702b006c00de8102⟩, ⟨0x74830c15a04d,23,0x22c0d50194006c04e0056813e018402e00e08102023c012001c81570186043805b01ab034e05600d801bd⟩, ⟨0x1860a8034019c010007,7,0x8801500780174069c08f01b0⟩, ⟨0xf907403541860a905202640b2046014805c010007,29,0xa2003c04dc0768120034a060c0c0017e02f8012c09081ae02ae032c0cc80b90266047806180b6035605600a101b201dc06b403e01a7⟩, ⟨0x7c8354186059024806402e007,24,0x350057407680f0003e01580a8815202a6040c0ab80ca018a02d80d581580336066405c8133023c030c0d380ee⟩, ⟨0x1860ad0340134092029,43,0x2640d88028030e01ac0be81c4009604840d7004e038a0074011007c032c05b00d8002b0174047805c01c001d400d00d681c3000200580ba80cb0186069c06a81b6038406780cf8036007201200ab81bd⟩, ⟨0x74030c0d00670268124050026,62,0x368114012a0570076814b01c401d40d281930322051c0bf818002fc05f0028804b024204b00d7004e00a6071400e8196021c031405b01ab02b0066c0cc80b9026605080d900ee005602e808f00b8038003a801a01ad0386000400b01750196030c0d380d5036c06780cf8036007201200ab8079⟩, ⟨0x1a907c83a01b00d506182e016e0a9,18,0x6381490278052c0c981840302031405b01ab02b0066c0cc80b90266047806181a7⟩, ⟨0xc305681a009a049,60,0x12a04a40a18121028e01cc03b0077039002d005081a9004801c40118072038e01e40e301c3035a000407500b801dc00b800b0034038000ac0cc0156033c067c05d017502f0032c08700c5016c06ac0ac019b033202e4099811e0186069c0d900e0006c00e4024015701aa06f40db01c2⟩, ⟨0x1f20e806a830c16e05902480a002e007,17,0x121009c01d80e281c8032c06780cf8157027204dc0d900780174069c08f00ee⟩, ⟨0xf907403201860b702c80a002e007,27,0x3c40258121035c03c007580da01d40728077015102a4054c081819e033e055c06500b603560560056813900f002e80d3811e⟩, ⟨0x25d0d483e41d00d506182dc15a0a9,17,0x5c00bc03480d8812d030e07200c1011e015402ac0b880cb0186069c0d80139⟩, ⟨0xc806182b409a007,69,0x950252050c090814700e601d803b81cc01d406a4018802d0396008000e81ad02dc05d40bc00c5016c056007000360072012006a81b6038404000ca0079021c06ac09c80b801bc02dc0818137014201b80808170019602ac03801bd013606c00cc0156033c067c0ab81b200f002080e480ad0336066405c8133018602e80d3811e⟩, ⟨0xd403a01860b80530110050005,23,0x1400058121013a01d803b819e033e055c0658199017204cc06180780174069c08f008b032801e408701ab⟩, ⟨0x64030c15a04d,60,0x1e0057406d00b501d4064c0c801c8030806080e700ee0028005c00081cd026e04e4050806e017001e0080807001bc02080e480ad02a205480a98103033005580cf019f02ae02dc055809b019402e80b801750196031405b01ab02b0066c0cc80b90266047806181a7036006c80de81c2⟩, ⟨0x30c15a04d,26,0xe18001006a02040090078017006d006101cf037a01840240039033c067c0ab80ba023c05b006580c3034e04380d581b0⟩, ⟨0x30c15a0a8,32,0x2008807d000f005406d403c0103029a06780cf8157019405b0065819b033202e409980c3021c06c001c00ba023c02d80d581a702b004080d781d0⟩, ⟨0x30c15a058,31,0x2b00180175019600e008101af01b202b40da01d101cc042806f81d0017405500d900c50336066405c8133023c030c05b01ab034e05600ab8155⟩, ⟨0x1860ad,15,0x2e00df813e03a402b40da01d1035e074008f00c3016c06ac0d38158⟩, ⟨0x3e4186026,49,0x4e03880714035801d005006580b601b0011802240d6803001d400bc0128001002006780cf80820336066405c813301b202b4061011e036c04f809c00b602b005d406580c3034e00d403c81940280074c08701ab00c200e40240157⟩, ⟨0x1f20c3,48,0x1a803dc031002200cc0750017002501b206d8056813e0184040c05b80aa010805b40ba80cb016c05600460089027000d40308039009002080cd81990002004003c8194028004380d580b90266047806181d3034e06780cf8157⟩, ⟨0x30c09e049,31,0xc006c802502ea032c01a806100720120041019b0332000400800790328050008701ab017204cc08f01d3033c067c0ab81bf0170075406181a7⟩, ⟨0x18604e,29,0x92027e06180c28083031a06300920143036c03940570154033e055c05d011e016c069c0ac0096036401e409c01940280074c08701ab⟩, ⟨0xc3,40,0x2bc0104063003d028a062c082810b0276042006b81d603ae04e00460194011205000e981b2018a02d808701ab033606640b680b90196030c04200aa034e06780cf815702b00554099811e⟩, ⟨0x56021807602c,6,0xcf819e0178021c04481d8⟩, ⟨0x19bb056021c076029,5,0x1000be000808e8060⟩, ⟨0x33760ae01d80a401c007,7,0x840210091015602100b70197⟩, ⟨0x4d80f206701d80dc052026,2,0x3600a3⟩, ⟨0x15c0ac01d80b8052005,10,0xd1019f001c06780428094018203240a001d8⟩, ⟨0x4001820be05c02bc1580a6050023808002e,2,0x660093⟩, ⟨0x37adb9203881a4076029,7,0x3ec040007f016e06680cc00c9⟩, ⟨0x1e00ac03800ec052005,8,0x110066c007019c021a02d80648140⟩, ⟨0x6d9010c03b,7,0x2ec0cc819e0336067c0ce01a1⟩, ⟨0x4b015807103280ec05a029,7,0x1880480067015402100460140⟩, ⟨0x26c07903380ec06e029,2,0x3781dc⟩, ⟨0x33d20f1077839c09e03b,3,0x2bc0a20106⟩, ⟨0x68542680b403c8194076029,7,0x190050006800f60274055009b⟩, ⟨0x33760f806001c4076038,8,0x1a0029006680c1019005c40cb81d8⟩, ⟨0x9a02d00f206501d80e006a024,4,0xc80280055009b⟩, ⟨0x980438190076018,7,0x2c802c80c40098013c02d005b⟩, ⟨0x36c0f305c02dc14c096,3,0x4a00a3016a⟩, ⟨0x6a6b37412c05a82a414a03b,11,0xf001f808c010e050009b006b00b602a804201d8⟩, ⟨0x1bd607582040f2071,5,0x118021e04400b28164⟩, ⟨0x1bd607803980e0066,5,0xff02ce04300868104⟩, ⟨0xdeb6c2c1cc0e4,3,0x5980b081a3⟩, ⟨0x22307f03f01ce0ba,3,0x5300b18162⟩, ⟨0x6a683680f305e02e0148034,6,0x4e009e029e05a40a301d8⟩, ⟨0x2800c003c8104076020,5,0xa500ba017005580aa⟩, ⟨0x37ac0d40660114076005,5,0x15003602c00d100cb⟩, ⟨0xdeb81a409a04902200a4028005,8,0x2700650034808b000e0020087007e⟩, ⟨0x35340f803c01980c803b,2,0x5980b8⟩, ⟨0x1bd6d8581a4092029,3,0x1f408201a3⟩, ⟨0x5580ec05802b814803e00f,3,0x1280218045⟩, ⟨0x1bd6d4d01980c803b,2,0x6580b3⟩, ⟨0x2a003480a404a005,5,0x194011604e00060069⟩, ⟨0x1bd607c01e00cc064,6,0x7c0112022c03f00d20104⟩, ⟨0xdeb035810c056,8,0x236067809a80ec01da068c0d001d8⟩, ⟨0x1bd6dc984041f20e1,3,0x5ac0af8160⟩, ⟨0x33cc1e008003841b00d706a8340140060,5,0x12e026004bc07a80f4⟩, ⟨0x1bd607c82e4152086,9,0xd1014c04b009d01a3029c065c05e81d8⟩, ⟨0x1bd60a4028c10c06802c014009a049,20,0x4c02a00000030006600600d18104017a059c08e01990336067401b803a008e06540cb81d8⟩, ⟨0x1bd6d6305201c20d105181c40d004f0268124040005,26,0x1f004602ec009c0bc817b01d0001407080f9003400b80d1810401d2056801b803a008e06540cb809a02d0057400a0006⟩, ⟨0xdeb6e4c1f20e106883041780ad051818008002c,8,0x10c03d80fd0123026405a00ae808b⟩, ⟨0xdeb6b181a20860300134032005,58,0x8881ff0282029808c808a019e025c04700e7013002a0006800300120160022017a004e05cc0b9017403fc001800a01a401d203900ad80370074011c0ca8054032e066805480a70332066c0ce80d602b2059c08e00bd0346041004d01070268046c0cf016802ba03c80a701d8⟩]
def os : List (Nat × Nat) := [(439,0xc3056819409a007), (440,0x3e41d00c305681a40cc04d), (441,0xf9074030c0d0065026812405a005), (442,0x4b80f907403601aa0c30548250048005), (443,0x1f20e806182b40cc04d), (444,0xe806182b40cc04d), (445,0x6182b40cc04d), (446,0x1860ad03c81a009a005), (447,0x6181e40b2049), (448,0xc303c81a009a049), (449,0xe906182b40f204d), (450,0x74830c15a04d), (451,0x1860a8034019c010007), (452,0xf907403541860a905202640b2046014805c010007), (453,0x7c8354186059024806402e007), (454,0x1860ad0340134092029), (455,0x74030c0d00670268124050026), (456,0x1a907c83a01b00d506182e016e0a9), (457,0xc305681a009a049), (458,0x1f20e806a830c16e05902480a002e007), (459,0xf907403201860b702c80a002e007), (460,0x25d0d483e41d00d506182dc15a0a9), (461,0xc806182b409a007), (462,0xd403a01860b80530110050005), (463,0x64030c15a04d), (464,0x30c15a04d), (465,0x30c15a0a8), (466,0x30c15a058), (467,0x1860ad), (468,0x3e4186026), (469,0x1f20c3), (470,0x30c09e049), (471,0x18604e), (472,0xc3), (473,0x56021807602c), (474,0x19bb056021c076029), (475,0x33760ae01d80a401c007), (476,0x4d80f206701d80dc052026), (477,0x15c0ac01d80b8052005), (478,0x4001820be05c02bc1580a6050023808002e), (479,0x37adb9203881a4076029), (480,0x1e00ac03800ec052005), (481,0x6d9010c03b), (482,0x4b015807103280ec05a029), (483,0x26c07903380ec06e029), (484,0x33d20f1077839c09e03b), (485,0x68542680b403c8194076029), (486,0x33760f806001c4076038), (487,0x9a02d00f206501d80e006a024), (488,0x980438190076018), (489,0x36c0f305c02dc14c096), (490,0x6a6b37412c05a82a414a03b), (491,0x1bd607582040f2071), (492,0x1bd607803980e0066), (493,0xdeb6c2c1cc0e4), (494,0x22307f03f01ce0ba), (495,0x6a683680f305e02e0148034), (496,0x2800c003c8104076020), (497,0x37ac0d40660114076005), (498,0xdeb81a409a04902200a4028005), (499,0x35340f803c01980c803b), (500,0x1bd6d8581a4092029), (501,0x5580ec05802b814803e00f), (502,0x1bd6d4d01980c803b), (503,0x2a003480a404a005), (504,0x1bd607c01e00cc064), (505,0xdeb035810c056), (506,0x1bd6dc984041f20e1), (507,0x33cc1e008003841b00d706a8340140060), (508,0x1bd607c82e4152086), (509,0x1bd60a4028c10c06802c014009a049), (510,0x1bd6d6305201c20d105181c40d004f0268124040005), (511,0xdeb6e4c1f20e106883041780ad051818008002c), (512,0xdeb6b181a20860300134032005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 439 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1f30f3478c3b31d90e547283601a28d1068232d1958ca064a31c18d8c3861a30b1848bb05d62d813b89584a8247123091048424111888744381d70e6072c3741b80db86c83501a40cf063830416b0b3056027812e079837015a0a6051825010c04c01c00bc022002 else (if page<2 then 0x50427a53d09cc4c926292b29534a924b92148e6472234519c8cd457a281138895449223d0fa87a43aa1c90c085c42ca14d0808374191f88f4a78e3ab9c30dbc6d33501a78d3861e2f61790bc45e02ef1774b7455629594149d647f23e917088043e21c10407ea3f1 else 0x6d8b6b5b54da96d4369db4cd9e6ce3669b30d8f6c13601afad766ba35c9adad6c6b0357daacd2c68a33c999ac91642b1bd8dac4561730a584ec1c5d82e9573ab8f5c72e056bab585a22cf5628af356c2b4d592a9e5492a3951aa8c545a94548ca415172885418a0b)) else (if page<5 then (if page<4 then 0x95ecaf254b28394149e24ed27593a485e41920a8edc71a37b1b18c8c60e2a51508a144de22b0ca852c256121060828c0ea04f0168083db5eacf547a83d3de84f3e79ebce1e20f06775bb55d90eb5745ba01cf6e626ed3765bacdd56e8b741b96dc76e036f9b72db7 else 0xc19e0bb04d819c0c604b0157f8bef5ed6f35795bc7dd6aea9733b8a5bcedd56c6b615aaed3f658b0ed852c155f1ae5d652ae5544a9f53fe9c747ba37512285f42ca10d07a81b3ff9fd4fa679d3c79e34f167893c29cdcd9e6cd36099a4c8a633311985cbca5932c7) else (if page<6 then 0xda06cff67db3dd89ec4b61facfd64eb13579abbd5d6adf553a90d44e9f34eba68d20e8db46ba2ed14689b449a23d09683b4019fdcfe67b33759adcd666772fb931c9864bb25b92cc95e4ab253919c8c63a31b98d4c5e62eb14f88ec3fe1e30cf865c31e17709583e else 0x7d0be83f40f9ffcfbe4ff1df877c1fe05ef5f7a7bc3da3ecef6078b38bdc41e2070f3877c39e19f0c7861c2fe1770b7859c2be14f09b84bc10e01efff7dfbeedeb6eff761bacdcd6e33717b8adc4ed976abb53da8ed4369fb41))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 37, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 7234 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 421) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg421 : ∀ k : Fin 1, 7234 ≤ seedRef (421+k.val) ∧ seedRef (421+k.val) < 7282 ∧ seedMask (421+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (421+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 421 ≤ i) (hi : i < 422) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg421 ⟨i-421,by omega⟩
  rw [show 421+(i-421)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg422 : ∀ k : Fin 1, 7710 ≤ seedRef (422+k.val) ∧ seedRef (422+k.val) < 7754 ∧ seedMask (422+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (422+k.val)-7710) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 422 ≤ i) (hi : i < 423) : 7710 ≤ seedRef (i) ∧ seedRef (i) < 7754 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-7710) := by
  have h := origin12Pg422 ⟨i-422,by omega⟩
  rw [show 422+(i-422)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7710 ≤ i) (hi : i < 7754) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh12) (i-7710) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 7710+(i-7710)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt12 (i-7710) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg423 : ∀ k : Fin 1, 7837 ≤ seedRef (423+k.val) ∧ seedRef (423+k.val) < 7876 ∧ seedMask (423+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (423+k.val)-7837) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 423 ≤ i) (hi : i < 424) : 7837 ≤ seedRef (i) ∧ seedRef (i) < 7876 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (i)-7837) := by
  have h := origin15Pg423 ⟨i-423,by omega⟩
  rw [show 423+(i-423)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7837 ≤ i) (hi : i < 7876) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (i-7837) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  simpa only [show 7837+(i-7837)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt15 (i-7837) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg424 : ∀ k : Fin 2, 7876 ≤ seedRef (424+k.val) ∧ seedRef (424+k.val) < 7919 ∧ seedMask (424+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16) (seedRef (424+k.val)-7876) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 424 ≤ i) (hi : i < 426) : 7876 ≤ seedRef (i) ∧ seedRef (i) < 7919 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16) (seedRef (i)-7876) := by
  have h := origin16Pg424 ⟨i-424,by omega⟩
  rw [show 424+(i-424)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7876 ≤ i) (hi : i < 7919) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16) (i-7876) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  simpa only [show 7876+(i-7876)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt16 (i-7876) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg426 : ∀ k : Fin 6, 7919 ≤ seedRef (426+k.val) ∧ seedRef (426+k.val) < 7961 ∧ seedMask (426+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17) (seedRef (426+k.val)-7919) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 426 ≤ i) (hi : i < 432) : 7919 ≤ seedRef (i) ∧ seedRef (i) < 7961 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17) (seedRef (i)-7919) := by
  have h := origin17Pg426 ⟨i-426,by omega⟩
  rw [show 426+(i-426)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7919 ≤ i) (hi : i < 7961) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17) (i-7919) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  simpa only [show 7919+(i-7919)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt17 (i-7919) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Pg432 : ∀ k : Fin 7, 7961 ≤ seedRef (432+k.val) ∧ seedRef (432+k.val) < 8003 ∧ seedMask (432+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh18) (seedRef (432+k.val)-7961) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Eq (i : Nat) (hl : 432 ≤ i) (hi : i < 439) : 7961 ≤ seedRef (i) ∧ seedRef (i) < 8003 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh18) (seedRef (i)-7961) := by
  have h := origin18Pg432 ⟨i-432,by omega⟩
  rw [show 432+(i-432)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Lift (i : Nat) (hl : 7961 ≤ i) (hi : i < 8003) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh18) (i-7961) := by
  simpa only [show 7961+(i-7961)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt18 (i-7961) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<8003, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State18) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs423 : i < 423
  · by_cases hs421 : i < 421
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs422 : i < 422
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs426 : i < 426
    · by_cases hs424 : i < 424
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
    · by_cases hs432 : i < 432
      · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin17Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin18Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin18Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 74 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh19) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 10, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<74) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<74) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State19]
  by_cases h : i<8003
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-8003 < 74 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-8003) hj
    change Sat f (wantedMask (i-8003))
    rw [q]
    exact outGood f good _ hj
