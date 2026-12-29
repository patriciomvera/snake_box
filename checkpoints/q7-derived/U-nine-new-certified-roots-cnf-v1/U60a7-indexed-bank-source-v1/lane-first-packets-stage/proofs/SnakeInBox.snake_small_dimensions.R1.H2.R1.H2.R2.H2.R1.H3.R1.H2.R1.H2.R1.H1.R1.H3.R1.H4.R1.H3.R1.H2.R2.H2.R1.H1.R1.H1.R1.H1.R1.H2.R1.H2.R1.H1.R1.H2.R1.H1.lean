import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6a6800c004, 0xdeb89200ca04900a0030010005, 0x6f5c1300790328154032005, 0x248014809c04a005, 0x19e905600ec052005, 0x66ec2500a803400e005a005, 0x29006702c0134092005, 0x6f5c0a002f0100030010007, 0xbc01e007, 0x13c01e007, 0x2b806402e007, 0x3380a404e007, 0x67a73760ae01d80c0052007, 0x290068030815c0aa0490110048014008, 0x6f5c0a00300100038018008, 0x6f5c0c204f0178080018008, 0x8c02600b003800c8058028008, 0x3614118070836419203b01c0080032008, 0x4a015006801c00a4048008, 0x33760a803400e004c008, 0xcdd89202500a803c8194070008, 0x1a9acdd85200d00580268124076008, 0x19bb0a401a00c20580278124076008, 0x5200ae0550278134092008, 0x5200ce06102a8134092008, 0x5200d006702a813c092008, 0x290110048014009, 0xc30248048014009, 0x6a68130009, 0x361400b, 0x9601b007803001680a804800c, 0x4200d, 0x13405a00d, 0x67a415c03e01800a804c00e, 0x67a425c0ae01d80c004c00e, 0xa703380dc05e028013c08c00e, 0x4200f, 0x11e00f, 0x3614013, 0x9a02d00e803c01a80c8048014, 0x1c80d4032015, 0x2a80d4032015, 0x12a015, 0x198d0cc035c1aa0d105c0264076018, 0xcc03601700a004c8250110018, 0xcc03841b00b804c8250110018, 0xcc03601700a004c8258110018, 0xcc7030c130018, 0x6a68130018, 0x492018, 0x690418003e01e00d4040019, 0x2080e4052019, 0x3c80e4052019, 0x28009902080ec052019, 0x66ec2500a803400d405a019, 0x3c80e406a019, 0x5e00f2076034015406a019, 0x2080e406e019, 0x3c80e406e019, 0x3c8104072019, 0x3c8164072019, 0x4c8164072019, 0x25c1240180072019, 0x25c1240380072019, 0x2c815c092019, 0x308164092019, 0x3c81640aa019, 0x1440a104c810003c01c, 0x7601d, 0x7601f, 0xa0030008203e01a80b4052020, 0xb003800c205702a813c09a020, 0x408104072021, 0x186023, 0x3280b4052025, 0x1a40ca025, 0x14a025, 0x14e027, 0x1b93d0a87c03500f907403041520a003800ec068028, 0x648224076028, 0x8003c41920c305c02a40e0028, 0x6a01700a90530290110028, 0x6a01d00b80548290110028, 0x2000fd07c83a01b00b505682a4110028, 0x6a01f20f10548290132028, 0x9202000f106483181880c105c02a4140028, 0x66ec150028, 0x4b2028, 0x9402a00d004902080d405a029, 0x6f5c0f206502a813405a029, 0x5480e4062029, 0x2080e406a029, 0x3c80e406a029, 0x2080e406e029, 0x3c80e406e029, 0x1a150fc03f41f20e106b8104072029, 0x25c03c8180072029, 0x25c07001e4072029, 0x1a9acc686641700a003c8184076029, 0x1b93d20830c0d2029, 0xf804001f20f10760340152029, 0x7602b, 0x4ba02c, 0x1b93d2087302020fd06181a007602d, 0xa603300ca05c028013408802d, 0xb803c00e2068033813c09a02d, 0x5c01e007903881b809a02d, 0x3881b40ca02d, 0x67a415c02e, 0xa804c8258124033819802e, 0x6202f, 0x3881bc0ce02f, 0x82031, 0x2040e2031, 0x76033, 0x97436819407a03501700b5052026011a034, 0x1b407a02f01700b505682a4128034, 0x30c168034, 0x6854168034, 0x4ca034, 0x2080e406e035, 0x1a9ad09e6ec16c036, 0x3c81dc0ae037, 0x50018008002080f8078038, 0x5e00f207603a01a00b0038, 0x1a15cdd89201e20c90618180082039, 0x4081e4082039, 0x6081e4082039, 0x25c03c81800b2039, 0x4081e40b2039, 0x9240b2039, 0x4081e40d2039, 0x9640d2039, 0x172039, 0x7a03b, 0x7e03b, 0x100078830c1820b8056813008003b, 0x198d0e004001820b8056828008003b, 0x64021809003b, 0x2a012c04001e20c306082e009803b, 0x19bb079033809c03b, 0x19e905701c409e03b, 0x372798d0f003e41c20d806682800c003b, 0xfc04001f20f407083540c003b, 0x1fe0c305781c00c203b, 0x337614006002000c203b, 0x33760f806082e40ca03b, 0xcdd84b82500ae05401e40ce03b, 0x3f01f008003e41d00d8068030c0e003b, 0xdb283c00e003b, 0x3440e203b, 0xe603b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x2800a2050826410003b, 0x1b93cf4028810c03b, 0x66e810c03b, 0xcc6827813803b, 0xcc6838414203b, 0x1b93080838418203b, 0x7c832418603b, 0x1c20df06e833c18603b, 0x6e4818603b, 0x1b93d2084041e203b, 0xcc683f81f803b, 0xdc983f81f803b, 0x36ce03b, 0x6f5b72603b, 0x26412e09200c0040, 0xd4d030010c040, 0xd2087002000bc05a82a4140040, 0x6904180040, 0x1b9307c02040e2041, 0x974182041, 0x2c8154092045, 0x33815c09e047, 0x4001c20d706182640c0048, 0x14409a049, 0x14409e049, 0xcdd85202000d0061828013206803001600a0049, 0x1840a2049, 0x2c815c0aa049, 0x3081640aa049, 0x3c81640aa049, 0x3081640ae049, 0x3c81840b2049, 0x192049, 0xa804c825812402b809c04c, 0x45a0e1067830c09c04c, 0x12c04001e20e806182b40e004c, 0x4420e1068030c13a04c, 0x358c1cc078830c15a04c, 0xcdd83c819804c, 0x1840a204d, 0x8003c41d00cf06182bc0e004e, 0xa804c8258124033015c04e, 0x358c1ce078830c15e04e, 0xd85663419c04e, 0x30817c0ae04f, 0x5201c20d906182640d0050, 0x5201f20d906182640d0050, 0x5201f20e106c830c0d0050, 0x7082040c2051, 0x3980f1064030c15a051, 0x6c281a8054, 0x3c81640ae055, 0x35340c806182600b2055, 0x3c81d40ca055, 0x6c281ac056, 0x3c81dc0ce057, 0x510218100058, 0x1c20c304c81e40c2059, 0x1b2059, 0x1ba05d, 0x6d981d40e607203800d4060, 0x1fe0f907883a01c20d805c02800e0060, 0x11684001fe0e106c03401740a004e0248114060, 0x45a10007083701b00d005d0248114060, 0x8003841aa0d00618274132060, 0x38210007083601aa0d00618280138060, 0x4500fd07c83a01c20d806802e0140060, 0x45a10007e83841b00d7068030c140060, 0xff07c83841ae0d20680318140060, 0xf004001c20de06c0340140060, 0x1f908003f41c20d806b8340186060, 0x9601c2061, 0x1a4103901a80cc064, 0x36cda4105d01a80cc064, 0x1b40d2065, 0x1b93d20830c0e2069, 0x1d2069, 0x18606b, 0x1de06f, 0x8003c419e0cd06182bc15a070, 0xf804001e20ec074038415a070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01a0070, 0x542070, 0x1ea075, 0x1f2079, 0xb0830c0fc07c, 0x202081, 0x186087, 0x8a41a00b00500238118088, 0x114834019a0ad054828011c088, 0x2a4132089, 0x324152089, 0x18608b, 0x33c15e08f, 0x186093, 0x10007c83a01b00d506182e016a094, 0x19406a0270130095, 0x5a8274132095, 0x6a82d4132095, 0x10007c83d81d00d706a830c170096, 0x5b827c132097, 0x6b82dc132097, 0x492098, 0x28413a099, 0x28413e099, 0x10007c83d81b00d506182e016a099, 0x3900f106c0324186099, 0x1c80708324186099, 0x6c8354192099, 0x6c835c192099, 0x7c83641aa099, 0x7c83641ae099, 0x7c83841b2099, 0x1860a3, 0x5a82b41520a5, 0x5b82bc1520a7, 0x4b20a8, 0x6082e416a0a9, 0x1c807883241860a9, 0x7c83c41d20a9, 0x4ba0ac, 0x6082f416a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x7883bc19e0af, 0x1820b1, 0x4ca0b4, 0x7c83d41aa0b5, 0x7c83dc1ae0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x1860bb, 0x18a0c3, 0x18e0c3, 0x1a60c3, 0x3a80fd07c83841aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x3c41a20c9, 0x7083641ae0c9, 0x3c41a20cd, 0x3c41a20cf, 0x3c41c20d1, 0x3f41da0dd, 0x5420f0, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae171, 0x37ae179, 0x442195, 0x45a199, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421b5, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4521cf, 0x45a1d5, 0x43a1d7, 0x45a1e1, 0x4521f1, 0x4581f1, 0x4581f9, 0x4601f9, 0xa804b8258, 0x353598f, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3615ac7, 0x3ac10107f83601ae0c3, 0x3e41e20d8064830c170070, 0x18603a, 0x3e01c20c30400124082039, 0x8003e41b00d706a8340186060, 0x12e03e41b00d706a830c080018, 0x7c835c1aa0c30340100030008, 0x320186071, 0x354186071, 0x30c0e2061, 0x618264102071, 0x6182d00e2019, 0xd806182200e2058]
def ts : List Step := [⟨0x618260112071,33,0x16000c07200120026005001a00f7009e03a009000a7013a04d405400e602bc057404e010d01e6026005081680146058c08100300038057c0b0012b⟩, ⟨0x30c15006803380e005a008,14,0xb000a004c02b015f02c004ac04e80f3026a02a00518163⟩, ⟨0xc3038819c0b0038,75,0x1b007c806f011801a803480bf01e803f0089007300e8052c0a2013f028c051408700ab022205bc08a811400cc02a4077807700f800e00690128013a04f409f00a801cc025804c00cd02d2027c09480f2023202b005680a102bc057404e00a3020400700b6003002be0580068812e02da05b80b580d301e6043406b816a014e058c0740127024c04940b4012b⟩, ⟨0x6181c40b0038,82,0x11010f009a01440a0804a028c0078087008900d6045003300a900ee00a40080079001401e8000007c0028024800100d001c605c000f8024002205700950097010c019404e8135026804d809b813e0150039804c00cd02d2027c09480f200e202b005680a102bc057404e00a3020400700b6003002be0580068812e02da05b80b580d301e6043406b816a014e058c0740127024c04940b4012b⟩, ⟨0x30c0e2058,65,0x2501ea0084062008d021e01340288141028c04cc087008900ee01e402a805600ae045001b803a006800f8042817102dc05b0018010202d602b0056807101e4034c090812202b804a80af81600256021c032809d02bc057404e010d01e6025804c00a102d0028c04f80d702d4029c0740127024c04940948163⟩, ⟨0x186071,51,0x19c03300a50100058403d80aa02a805380500149029402c40b5810701a200bc067004201aa05c806b816a019a05a404c00a1017605a00730125024c049c09480e802b6057c0b0012b010c021c0538139015005780ae809c021a03cc0518163⟩, ⟨0x3800c305c02b4140040,14,0x4480ac0252029004a8173025805780ae809c021a03cc0518163⟩, ⟨0x1920c305682640b2039,26,0x48807d00fe05d004d81480102053004c01060142027409c80a802ba027008680f3014602540b981630258021406a8082⟩, ⟨0x1860ad04c81e40b2039,35,0x3700ba00db02c804c406680d7013602e005d008101e00494093012701d004ac05381390150029004a8173025805780ae809c021a028c04280d5011405d40b180f3⟩, ⟨0x3820d806a830c132060,22,0x6e00db014805780ae809c021a03cc051809f025204c406b80a701d0049c0930125012a05cc0b1812c⟩, ⟨0x25d07c830c1700990300164092040,58,0x718068003202bc0668177018c039c051009401ac0380047015901b405540ab0148028e05180590174011002b007c00fa0240025c09d013b015002900af015d0138043407980a300cc045006a801b003a0098095809f025204c406b80a701d0049c0930125012a05cc0b1812c⟩, ⟨0x7c83601ae0c30568180082039,33,0x11301d601580ab811700be037807080a501be0488091809d014805780ae809c021a03cc051809f025204c406b80a701d0049c0930125012a05cc0b1812c⟩, ⟨0x22c07c83601aa0c3030012408202d,31,0x16003b00560236044c073808f012805600ab809d026a02a0052015e02ba027008680f3014604c406b80a701d0049c0930125012a05cc0b1812c⟩, ⟨0x4ba0c304c81800b2039,43,0x29409200d902a605e806d80cd016c03440bc81780262027c06b812501f003e80930127025203a00958120014e029004a8173025805780ae809c021a021403300d5011405d4079809802ec04500518163⟩, ⟨0x7c83601aa0c304c8104072037,20,0x22603ec07f005600ea017403c009d014802540b9812c02bc057404e010d01e6028c0b18085⟩, ⟨0x7c83601ae0d5068030c1700ad04c8100030008,22,0x4a015902ac039c0a4014602ce05d00218044008a029004a8173025805780ae809c021a03cc0518163⟩, ⟨0x7c83601ae0d50618264082039,28,0xac016c089807601fe0414080811c00f205f00ae012a02be0580095809d014802540b9812c02bc057404e010d01e6028c0b18085⟩, ⟨0x25d06182640b2039,31,0x500015814702fa05d0021817e01a2033405c80b702f602600bb001b011405d401e80d501e604340948026003a04ac02200450146058c0428114⟩, ⟨0x9741f20d80618264080039,56,0x5800a00150027021c013007b00ef009c015002b011e02b205000ab014100c6039c0a40147028c00540ba0088008602b00af8160008801140430072013a04e009d00a8014805780ae809c021a028c08a017f003602280b10095025802140b9816301e60074013012b⟩, ⟨0x74030c01e007,18,0x3600c3011800200048128013a029004a8173025805780ae809c021a03cc0518163⟩, ⟨0x22d06c03201860b8056828013205801800b4040018,42,0x720006000200000c0802a005803d802b000e00c6039c0100015018003300a0014f01d004800af8160014e027409d00a802bc057404e010d014602540b9812c003602280b180f3003a00980958031⟩, ⟨0x4ba2480d403e41a20c304c8124072020,46,0x87011a00a80158036808400c6003c0100015018c030406b8130025e04c40928126024e04a009480e802be0580053809d027402a00af015d0138043407980a301dc02540b981630258019808a017f00360074013012b⟩, ⟨0x68030c140099034016009e049,21,0xb40166005804e813a0150029004a8173025805780ae809c021a03cc051816300360074013012b⟩, ⟨0x12e83e41b00c30500264072018,54,0x5e00c50308054403b814d008c030002b0110002a044c0738094030605600ab81420304057c0b00087013a04e409d00a801dc02900af015d0138028c0330114003602280b10095025802140b98163003a00980958070015c01200c000d302fe03cc0868031⟩, ⟨0x30c142099,5,0x9e020604100948163⟩, ⟨0x4ba0f906c030c132039,46,0xac811f0286047402900a6021c014c08980f600f201d402b0039006400d40c28048015c06000ae012a02be05800958086010e027409c80a8014802540b9812c02bc057404e00a302c602140c3011401a605fc079810d⟩, ⟨0x25d06c030c132039,37,0x1500360228083014b028c05d004400ac00fc020c04c0187004c00740af81600256027409d00a8014802540b9812c02bc057404e00a302c602140c3011401a605fc079810d⟩, ⟨0x7c039c1c806c83241860ad04c81e409a02d,53,0x23023003a40768024022e02c00638047014a0314048009301c80164061005601a2033406b811202120420083812d024a0498093812901d004800b0012b014e02740788099013404d409b813c0150029004a8173025805780ae809c021a03cc0518163⟩, ⟨0x25d06182640f2039,39,0x5400d808a031205580a9014b028c05d004400ac00fc020c013001d02be0580095809d027402a0052009502e604b00af015d0138028c0b18085030c019808a00d302fe03cc0868188⟩, ⟨0x12e830c132039,57,0x6e003c01b002580e50186023007180170030008005f008401ce003400d80d1019a035c045010b0214043005080980314062008a0066024a04980938128009203a0013001d0256025c0430065014e027409b013a0150029004a8173025805780ae809c021a03cc0518163⟩, ⟨0xf906c830c132068,16,0x16a035c064810c024a049809380e8014e04e805400a3011402840b180f3⟩, ⟨0x74030c15a04c,22,0xab80ec029e045809780c0018204a00b0012b013a029004a8173025805780ae809c021a03cc0518163⟩, ⟨0x1f20c304c81840b2039,18,0xbf016601a2033405c80b7007a04ac04500a102c603cc0c6008402b4062c0770173⟩, ⟨0xf906182640c2039,41,0x180010061808c031a005800a818e0250057c0b0009d027402a0052015e02ba027008680a301080068024801d004c04ac02d0057022604400ad018b01dc02540b9812c011402840b180f3⟩, ⟨0x7c830c132039,42,0x6d013202b0019004a015601ba029406c013101ae063c0c60113024a03e007d0126024e04a40740120014e029004a812c02bc057404e010d01e6028c0b18085030c015c088008402b4062c0770173⟩, ⟨0x30c132039,42,0x4f010001fa00b801680c80196034c03a807900c4035002e005e006801800308098032003d8042011000ae05680c58186021a04a40ae012a02be0580095809d01e604e805400a302c603b80b98085⟩, ⟨0x30c0f2039,34,0xa808a0106022c02800d30158015802b803c007600d004e813a015003b8052009502e604b00af015d0138043407980a302c60214018001c0322057c0b0012b⟩, ⟨0x30c0b2039,34,0xb2813101a2035c06680400082033c06a8125024c049c07400a7014802540b9812c02bc057404e010d006006440af81600256022805080980324028c0b180f3⟩, ⟨0x618180098039,34,0xba0033029001580a801130180063408a009f007c035c0928126024e04a407400a7013a03cc04a81730258021408100300322057c0b0012b013006480518163⟩, ⟨0x3e41c20c3034018409c04c,29,0x94022605600ab8110017a0328071013a015002900af015d01380434051812f018202540b9812c016a0228050808c013a058c0798128⟩, ⟨0x30c0d0039,45,0x77017800d8088011301d4063408a0066007e065404600160328030400a8128013a04d409d00a801dc029004a8173025805780ae809c021a0408018001c0322057c0b0012b0114028404c01920146058c0798193⟩, ⟨0x6180e405e020,43,0x7802580e501c60018000000700dc03a004b808600ca04d809d00a802bc057404e010d003806440af81600256064c01000660164063408a015a010803b80b980e7032c022805080980324028c0b180f3⟩]
def os : List (Nat × Nat) := [(366,0x618260112071), (367,0x30c15006803380e005a008), (368,0xc3038819c0b0038), (369,0x6181c40b0038), (370,0x30c0e2058), (371,0x186071), (372,0x3800c305c02b4140040), (373,0x1920c305682640b2039), (374,0x1860ad04c81e40b2039), (375,0x3820d806a830c132060), (376,0x25d07c830c1700990300164092040), (377,0x7c83601ae0c30568180082039), (378,0x22c07c83601aa0c3030012408202d), (379,0x4ba0c304c81800b2039), (380,0x7c83601aa0c304c8104072037), (381,0x7c83601ae0d5068030c1700ad04c8100030008), (382,0x7c83601ae0d50618264082039), (383,0x25d06182640b2039), (384,0x9741f20d80618264080039), (385,0x74030c01e007), (386,0x22d06c03201860b8056828013205801800b4040018), (387,0x4ba2480d403e41a20c304c8124072020), (388,0x68030c140099034016009e049), (389,0x12e83e41b00c30500264072018), (390,0x30c142099), (391,0x4ba0f906c030c132039), (392,0x25d06c030c132039), (393,0x7c039c1c806c83241860ad04c81e409a02d), (394,0x25d06182640f2039), (395,0x12e830c132039), (396,0xf906c830c132068), (397,0x74030c15a04c), (398,0x1f20c304c81840b2039), (399,0xf906182640c2039), (400,0x7c830c132039), (401,0x30c132039), (402,0x30c0f2039), (403,0x30c0b2039), (404,0x618180098039), (405,0x3e41c20c3034018409c04c), (406,0x30c0d0039), (407,0x6180e405e020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 366 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x33f19d0ce46713359980cbe65732a1918c7663631a1830bd85e02ee970cb765ba2ad93ac9864c224c11fc8da44321690648243f11f38ec872836d1a20d0465a32718f0c286123041760b885842a314789e04ca24c12208c445622910a06dc2f016b0968434084011 else (if page<2 then 0x668b335998cb664c320d8dac2b615309d84abed5edaec1746b9d5ba2d7d6bab5b579ab7d5a6ac955eaa49482a33510a7213749b34d8a66d3349924c8a60d2e295d4aca54d28693f498a4ad25090c477a3991a2892447a1d50807d73d79db4eae70c36a1ab8d3c69d else 0x7f43ed5f26f917bf3d59ea6f507a7bd39e8cf437a13cf9e62f19777bb55d6ae8072938b5c3edda6ecb745ba0dcb6e036fdb7cdba6d8b6b5b4eda66d1b685b40d9e6ce366db34d986c83631afed7d6be35e5aead726b835b5ac8d626b0357d9dace6672b3859c0cdc)) else (if page<4 then 0xb30d8cec5f62bb0a582abe3594abbd5caa5d51fa7fd0f684f4219fd4f167693af9b94d9e64530b9794bae54b27893a49c643f20c8ff47f23ef1e08edc74a3a31ba8d8c6463071728b2c5722a514a8a144e626f11187a435e1ad0d5850425612108d82dc07e020ff6 else (if page<5 then 0xd98eca7629acfd64eaf3553a89d3e69d74d1a55d1767b33759adccf660b2fd931c9864bb25b92cc95e4ab253926c91e46b2338dcc5e62eb14f8a3c4761ff0dd863c2a613f08583ec1760630057f8bef5ed6f1f6edb765baadcb6e4b6fdb7ad9f6a6b50da7ece766f else 0x3dddeecf75fbabdd3ee3f6c7b5bd9dec5f6072878f3c33e18f0bb859c2be137043807c02df86fbf7b1bbddddeebb757baadd4ee9b74bb9edce6e6b733b8cdc5ee2b711b6dda9ed4b6a3b40))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 33, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 353) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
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
theorem origin2Pg353 : ∀ k : Fin 1, 7282 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 7327 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (353+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 354) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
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
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg354 : ∀ k : Fin 1, 7327 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 7367 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (354+k.val)-7327) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 355) : 7327 ≤ seedRef (i) ∧ seedRef (i) < 7367 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-7327) := by
  have h := origin3Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7327 ≤ i) (hi : i < 7367) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-7327) := by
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
  simpa only [show 7327+(i-7327)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-7327) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg355 : ∀ k : Fin 1, 7837 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 7876 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (355+k.val)-7837) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 356) : 7837 ≤ seedRef (i) ∧ seedRef (i) < 7876 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (seedRef (i)-7837) := by
  have h := origin15Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7837 ≤ i) (hi : i < 7876) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh15) (i-7837) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  simpa only [show 7837+(i-7837)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt15 (i-7837) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg356 : ∀ k : Fin 10, 7876 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 7919 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16) (seedRef (356+k.val)-7876) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 366) : 7876 ≤ seedRef (i) ∧ seedRef (i) < 7919 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16) (seedRef (i)-7876) := by
  have h := origin16Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7876 ≤ i) (hi : i < 7919) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh16) (i-7876) := by
  simpa only [show 7876+(i-7876)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt16 (i-7876) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7919, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State16) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs354 : i < 354
  · by_cases hs353 : i < 353
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs355 : i < 355
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs356 : i < 356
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
theorem osLen : os.length = 42 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 42, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<42) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<42) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State17]
  by_cases h : i<7919
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7919 < 42 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7919) hj
    change Sat f (wantedMask (i-7919))
    rw [q]
    exact outGood f good _ hj
