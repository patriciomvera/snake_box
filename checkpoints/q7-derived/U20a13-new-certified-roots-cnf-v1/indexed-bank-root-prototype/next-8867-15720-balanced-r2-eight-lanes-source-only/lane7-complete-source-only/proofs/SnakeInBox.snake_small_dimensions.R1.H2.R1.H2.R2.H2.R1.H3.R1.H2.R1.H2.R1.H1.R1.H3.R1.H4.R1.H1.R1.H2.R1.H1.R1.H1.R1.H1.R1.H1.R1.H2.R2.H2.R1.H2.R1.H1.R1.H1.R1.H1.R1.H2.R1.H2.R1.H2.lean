import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6520114004, 0xe005, 0xc8044012005, 0x54012005, 0x114012005, 0x8801c40a004100c8044018005, 0x4401a005, 0x4400a00410148080022005, 0x4400e20500148080022005, 0x26005, 0x6402a005, 0xd402a005, 0x5300fa071028013402a005, 0x3280d404a005, 0x2a813408a005, 0x32813408a005, 0x32ec0900090040014006, 0x21c04e017007801e006, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x27013204600b002000c805001e008, 0x4600f202000c8058028008, 0x10007d03c81a00b00350100064028008, 0x8c01e40b00350100064028008, 0x8c01e40c20410100064028008, 0x40a05a01d007803600a, 0x40a06a01d00b805800a, 0x42206a01d00b805800a, 0x14a02d013809600a, 0x1d600b, 0x4400a0030010004401c00c, 0x88013c09a030010007c02200c, 0x8240b803c010006802800c, 0x1bd6dd488240b803b010007c02800c, 0x10481840b603c01d808002800c, 0xa603300b8050026812808800c, 0xa603300d805c028013409400c, 0x27807c02200f, 0x93c02e00f, 0x1bc05e00f, 0x37813c09600f, 0x11e00f, 0x184042011, 0x4001d60e806082a413208703880c4050011, 0x3880c4052011, 0x3880c405a011, 0x3880c405e011, 0x388104062011, 0xcf3066016a0a004b021c050018, 0x67983300b504f821c050018, 0x5600f005902b0150090018, 0x66e0130018, 0x3c81840b2019, 0xfc07601b, 0x1ec07601b, 0x16c09601b, 0x17c0b601b, 0x13601b, 0xcf02f814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x3645ac70b003800f206102c814004001f, 0x3f80fc05e01f, 0x30817c09e01f, 0x3f81840be01f, 0x19b80880278120087038813c060020, 0xb0038010007f030813c09a020, 0xb0038010006102d814009e020, 0x19b808804001f20eb06883301920c10548264124090038814009e020, 0xb0038010006102e01600a0020, 0xb003800fa07903081600a0020, 0x1b22d6385801c008002f01700a0020, 0x8500e806c0340194088024, 0xeb068033c19a0c906082c0152099047021c098028, 0xe806c02dc1600a904c822010e028, 0x1f20d006482e01600a9050026410e028, 0x3820eb06c02e01600a9050026410e028, 0x22507583a01820b0054826410e028, 0xf107583a01a00c1054826410e028, 0x10007883ac1d00c1054826410e028, 0x4b2028, 0x13806601520a004c825810e029, 0x1b406202d, 0x3881b409a02d, 0x3881b40ca02d, 0x3e81c40da02d, 0xd370aa81740ae056010407a02e, 0xb802000f2071033814009e030, 0x36a017007581f40f2071034014009e030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x9c4072031, 0x162031, 0x2e807c03a81900a8034, 0x34dc0ba05a02b8158034, 0x4ca034, 0x3c80e406e035, 0xbc02000fe07903a01a006e035, 0x3c8104072035, 0x3c81d4072035, 0x17c04001f40f40790388134078035, 0x10407a035, 0x1f407a035, 0x3c81d40ca035, 0x3e81e40ea035, 0x34dc0c105f82b013e036, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x9940ea039, 0x7a03b, 0x3f81f40f603b, 0xbe03f010007d03a01b00b803c, 0xbe03f010007d03d01d00b803c, 0x15509380fa03d, 0x6f5b75217e07f02000f206e033818409e03e, 0xbf03f80fe07a038818409e03e, 0x17e03f, 0x2aa12704001820b004c8258110040, 0xe0030417c0bc05c02c0140040, 0x10007883ac1d00c105c02c0140040, 0x15507002000c105c02c0140040, 0x4e2040, 0x6c882020eb068813c09a041, 0x4081c40c2041, 0x4081e40c2041, 0x6082fc162041, 0x192049, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x1840ba04d, 0x3881b40ca04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0x99019a04d, 0xd646a6c19c04e, 0x3f81bc0ce04f, 0x3f81c40de04f, 0x5801c008003081780b0050, 0x5c010007103701b00d0050, 0x1b22d6381680ac054, 0x1840ba055, 0x1aa055, 0x17c0b2057, 0x1bd60ff04782000eb03c81dc0ba057, 0x3f81840be057, 0x3f81e40ee057, 0x5e010007903b01d00d0058, 0x3645ac703c81840b4059, 0x37540f807581840b4059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x3f81f40f605b, 0x1f40c205d, 0x1ba05d, 0x1be05f, 0xd916b1c1c0060, 0x4081e40e2061, 0x4081f40f2061, 0x21403901a80cc064, 0x36a1b2107303900cc064, 0x1d40da065, 0x3f81c40de067, 0x1baa07c03c01d6069, 0x1d606b, 0xdbe07c01d60d006482c0152070, 0xdbe6d3c1e0070, 0x1e2071, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0x1f2079, 0x7f01fa0f4075833417807c, 0x37ac1fc08003ac1b807c, 0x7f02000fd07d03b01b807c, 0x3f810007e83d01d607c, 0xdeb6ea41f807c, 0x55a07c, 0xff04001fe0fa077037817c07e, 0xdeb6ea41fc07e, 0x202081, 0x6520114086, 0x3ac1bc0d806783241700a004c8238110087, 0x9601d00d805c02c01520a004c823c110087, 0x3fe0e807203601a80c905c0264110087, 0x6482a4112087, 0x7381d60d0067832411c087, 0x67827c11e087, 0x4f826412e087, 0x5b826412e087, 0x2000f107583a01b00c105c02a4132087, 0x11283a01b00d006482e0132087, 0x67832418e087, 0x1d608b, 0x7381dc0d0067832818c08e, 0x7401e00e00688338198090, 0x6c8b58e093, 0x304142099, 0x6082e4152099, 0x7c8364192099, 0x6f81fc0bf05d02d815c09e, 0x49e09e, 0x7f830417e09f, 0x1ba0a1, 0x7883041620a9, 0x6082e416a0a9, 0x7c83041720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01d00b0, 0x3e80f807a83901a80b4, 0x4ca0b4, 0x4ce0b6, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x8083fc1820bf, 0x93c1be0bf, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x68833c19a0c9, 0x78834419a0c9, 0x78834419e0c9, 0x7483641a20c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x3f41ba0cd, 0x3d41ba0d5, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x5560fa, 0x55a0fc, 0x40a10f, 0x408111, 0x410111, 0x418111, 0x422111, 0x432111, 0x41a119, 0x40a11f, 0x40a14b, 0x41214d, 0x42214d, 0x41a159, 0x408161, 0x410161, 0x418161, 0x420161, 0x42a161, 0x430161, 0x422171, 0x412175, 0x41a179, 0x41217d, 0x40a17f, 0x440199, 0x44a199, 0x450199, 0x43a19f, 0x44819f, 0x43a1bf, 0x4381c1, 0x4481c1, 0x4621c1, 0x43a1cf, 0x4481d1, 0x4381f1, 0x4401f1, 0x4481f1, 0x4601f1, 0x4421f5, 0x4381fd, 0x4421fd, 0x4481fd, 0x43a1ff, 0x4481ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0x5582aa0e0030417c0bc05802a4140040, 0x8a41f20cd06482e01600a9050026410e028, 0xab05202580cc03f81b00b80548280132087, 0x17e07f02000fe07a03c81c40ce03e, 0x7041d60cd06483041600a904c821c098028, 0xeb06683241820be05e02c01520990438130080028, 0x15505f019a08003e81e40e204d, 0xdeb83ac1c00c1, 0x2000eb06c030415209904381c4062011, 0x1d60e00640304152090, 0x36440eb07001f40e205b0280050022008, 0x6c8839c160075838019a0c904001600a0020, 0x7c83ac1c00c105482400a004c, 0x5802000eb070032418208002e0140040019, 0x7c83ac1c00c105482400a0019, 0x1baa07582000fa078038814009a0480180080022008, 0xb083ac10007d03881700a004d02200c0018005, 0x10007583a01c00d8064830417009904401f40f00710280134060011, 0x2000fd07c83a01b00b805a8280132087]
def ts : List Step := [⟨0x8884001d60e807003601980c906082e011008003c014009a03c010006002800c,54,0x5a80cd007802d802000430038008c05d800e011c00c801c008f01380080023004802160414081810201fe03f407e00fb01dc03c4079801d015402b009880f701e4000005c00f4018801fc041009d025804a807b0033025203d4095812d025e04c0099813b⟩, ⟨0x16008003e41d60e006082a4120050,77,0xb5024a033406100b6008a010c02100870172027002400f1018e0208014801e028e019803e007a024e02d007c00f30016017c06a80da01a8021806c01460166051405501310190050005700bc0278029c06080d101a602ac07900ac01ee032809e8033028402e0003002a0020000400e8128025203d4095812d025e002400000f4018802740980133027604b009500f6⟩, ⟨0x8003e41d60e006082a4120050,87,0xe808a807e0184013005f8045003e010800e00370072008c01001040204041c0848106029000a4002001e0010004c0a3806600f801e80058127010c017c06c0146016602d00a2813c014e030406a00d501b403e007980aa026203dc05580f20158031c003002a0020000400e81280012000005e00b801e8031005700d101a602080a0009d025804a807b00c8019400cc0a1012901ea04ac096812f026004cc09d813d⟩, ⟨0xab01fc0f907803ac1c00c10548264120031,52,0x1bc02e407500c6026a044c09a00ba026c037006c811b00a201e8026804b00980138016002f00ba03e007980ed0020000400e8128025203d4095812d025e002400000bc017003d009800c401a2034c06400ca027a029c0558133027603c805600f7⟩, ⟨0x3e41d60e006082a4120050,61,0xbe017200f004380410138010c02401440008050c0a500a7016c02cc07c80df01c6038805b81490194032001981420104050006880ae015404c407b80ab01e402b0003002a0020000400e8128025203d4095812d025e0024000009d025804a807b007f017804f405c00f4026004cc09d80c4⟩, ⟨0x1c007d03c81c40d00610280064022005,17,0x7a00280014009010001fc01800840109002c011c003002a0014000801a009e⟩, ⟨0xab055416103c81c40b00500100064022005,12,0x24e018003d0017000a040007f0108021200180050002⟩, ⟨0x2000f807583801920c10388140032011,34,0x8d013f024202000580082013605040a680b40298029004f00a801f003cc097800001e803100150034015203c8056013101ee02740980133027604b009500f6⟩, ⟨0x55416103c81840a001900a0044018008,14,0x93007a00c0009800c0017002a004808000fe021004240150034⟩, ⟨0x8003ac1c00c105482400a0019,62,0x3c80d000fa035c0a080ec0136033805880b202320480091011f023a035806780d2014e053807700f001e202ac09e80b3008e053c001000a000c03e0079803400540040000801d025004a407a812b025a04bc004800001e8031004e8130025804a807b00a9029604cc09d80aa015804c407b80f2⟩, ⟨0x3ac1c00c105482400a0019,47,0x23004680970122022802300b6016e03900a800b3008e053c01a0002001403e007980aa000c00a80080001003a04a009480f5025604b40978009000003d0062009d026004b009500f60152052c0790133027602b009880f7⟩, ⟨0x1baa0b003e01d60e006482e014009904401f40a0020,31,0x2f805c80870078011004e003e012a02580240047017003d0062012901ea04ac096812f013e02a407900ac026203dc04d009d026004b009500f6⟩, ⟨0xd6404402000eb064830415209904381c40a00280100044018008,29,0xbf00ec00f001e8025010e02f408d011701d001e4014813c005600bc02e8012002603e0079812a01ec04a407a812b025a02f006400c9⟩, ⟨0x10007583341920c1054826410e07102600c4050011,8,0xf204e0017805d01f003cc06400c9⟩, ⟨0x1bd610488142e011007582000fa07903881a00b80500180080028011,26,0x1080110034009c02b001e00b6016802c80a5003a02a809880f7026402ac07900ac0002001800000f4026004cc06200fa⟩, ⟨0x6f584122050b804402000f807583241820a904c82000fa07102e0140040011,39,0x2fc03b003c007a008400d002e005a00bc02e81550006054c05200080150029400e80f801e602a809480f5025604b40978006000002f005c00f40260031005480f2026602b009880f7⟩, ⟨0x37ac20910285c022010007c03ac1920c1054826410007d02e0140040011,19,0x1c03c0050019e0348053815601ee02ac07900ac000002e007a01300266031006400c9⟩, ⟨0x1bd60bf04041d60c906082c015209904701f40e20610260100076028,27,0x128072808700e801bc05b00dd00ea04e404000aa015804c407b80f2025403d809780b801e804c009980c401b801e807c00f3⟩, ⟨0xeb070030415209003e81c40a0008,71,0xa000e013e0048022c006013a010a056000d0029005c00b4017805d0024004c05280f801e6001808801020208043c0ab810c020e041804d009f015203c8056013101ee002007f010902a40324064003302a202f005c013d00540040000801d025004a407a812b025a04bc004800001e8031004e8130025804a807b00a4015004cc09d814b⟩, ⟨0x7583801820a904801f40e2050,81,0x6a00c204e4040006b00ca01a40300126006c00f001e809400400084011006e01b8006803d002e005a00bc02e81550006056405200080150035005280f801e602a8003009f015203c8056013101ee0268083010c01fc04240878107021c04200a900c9019000cc0a8814b017802e009e802a0020000400e8128025203d4095812d025e002400000f401880274098012c025403d8099813b⟩, ⟨0x6df02200fe07583401920c1054826410e0700280080022005,26,0x6580c0017e01dc02900dc0232044808b007a023e047808e0007014c013c06a80da01f003cc06400c901a4033c05380f7⟩, ⟨0x20910283f01d608003f81f40e805c010007802800c,11,0x6401b009900e20080039003d003a03e0079810f⟩, ⟨0x3ac1c00c105482400fa050,84,0x7e01cc044001a0142014c042001f004201c0033815c00d2002c030012700f401ec040008701cc039c0ad80b601f2038407000a702b4055c08780fe021804400838109020c054804d009f01dc03bc05280f801e602a8097013201560018015001000020074094000900000274096012a01ec02f009e80b801e80310054814b01e402b009880f7019003240198151025203d4095812d025e04c0099813b⟩, ⟨0xdeb05802000eb070032410007c03c81740a0020,16,0x23404fc0908094010002c004b8082013604bc04e8130026604b009500f6⟩, ⟨0x6f582c010007c03ac1c00c905c028013208804001f00a0020,31,0x2e405f00870078011004e003e012a0258024004602bc0274096012a01ec02e007a00c4025203d4095812d025e04c005480f2026602b009880f7⟩, ⟨0x67985582aa14809c03300a00438130050018,11,0x20406c80cc018000c401800d8024e00cc0948051⟩, ⟨0x7381d60cf066832411c087,5,0xe5018a030c07880e9⟩, ⟨0xdeb0a4041217008804001d60c906082a412008003e01c40d005c0280130040018,62,0x1d80bf016c00940210089010e058401c802000ae01e80b00112023404500918121004e00a4058005b003c03ac0aa008001a8035406d00f801e604a807b00c8016802cc05500ac026203dc079000302a6002001980060020000400e8128025203d4095812d001202e0097800001e804c009980c4⟩, ⟨0xdeb0ab041220508003ac1820b803881700620280100060028011,37,0x310078044806c00210230049c00d007900f400b8016802f00ba029400e80f801e602a8056013101ee03c805c0006000003d006200c8006604a407a812b025a04bc0980133⟩, ⟨0x1bd6148082440a17008804001d60c906082a412008003e01e40e206802e0140040018,51,0x4401080580034028401380540106016c02d001e02c6058807700ef014a02a809880f7025c04b009500f6026402ac07900ac019202d007d000302a6002001980060020000400e8128025203d4095812d001202e0097800001e804c009980c4⟩, ⟨0x8003ac1c00c105482400e2050,76,0xbc018c051007a00d8024c0b0009000b404480920154024604840460094010002c004680970104026c0b20008021c043407f010c020204200838109020c057c052009e015003e007980ed00540040000801d02500024000009d025804a807b00bc027a02e007a00c40152052c07900ac026203dc06400c90066054409480f5025604b40978130026604ec05a015d⟩, ⟨0x4001d60e006082a4120050,47,0x42c07f815f000e01f403c0050019e03480538165015600a80080001003a04a00048000013a04b009500f6017804f405c00f4018802a40a580f2015804c407b80c8019200cc0a8812901ea04ac096812f026004cc09d815d⟩, ⟨0x375416007c03ac1c008003f81700a0020,9,0x98012a0120023009d026004b009500f6⟩, ⟨0x1baa0b003e01d60e004001fc0a0020,17,0x910114023004a008d012e059c04e8130025804a807b00a901e402b009880f7⟩, ⟨0x37ac29010488142f00eb064830415208003f81f00f207103401700980310140080030011,49,0x6200d402b401e00af00420488005811100c00580093801a00f404e4017002d005e017406a00a5003a03e007980b8000c000007a00c4019000cc09480f5025604b405a00db016602a8056013101ee03c8040012f026004cc09500f6⟩, ⟨0xdeb085042220908804381d608003f81c40d005c02800c0040011,28,0x36015401080a00022028c04480270006016c02d001e0026029400e80aa015804c407b80f20002001800000f4026004cc062010c⟩, ⟨0x6f58520214108882440a17808803f81d60c906082a410007c03c81c40d005c0280080030011,41,0x4900d0020c007800d014004dc01a80360040002c030006e024e006803d0169005c00b4017816a014a007407c00f3000c02d005b00aa015804c407b80f2022003e8004000001e804c009980c4⟩, ⟨0x36441780ba05c01d608003f81f00f207103401840ba050,20,0xb40170051012700bc01b4032006c012602480460094011a025c07c00f3025804a807b00b4⟩, ⟨0x1d60e006082a4120050,53,0x16b01fc05b0087010d021804280840107021204180b400a4014e02d807000e4016e0598059815d02a202a40a580aa026203dc07680ab01e402b0015001000020074094012901ea04ac096812f0012000007a00c4013a04c0099813b025804a807b013d⟩]
def os : List (Nat × Nat) := [(327,0x8884001d60e807003601980c906082e011008003c014009a03c010006002800c), (328,0x16008003e41d60e006082a4120050), (329,0x8003e41d60e006082a4120050), (330,0xab01fc0f907803ac1c00c10548264120031), (331,0x3e41d60e006082a4120050), (332,0x1c007d03c81c40d00610280064022005), (333,0xab055416103c81c40b00500100064022005), (334,0x2000f807583801920c10388140032011), (335,0x55416103c81840a001900a0044018008), (336,0x8003ac1c00c105482400a0019), (337,0x3ac1c00c105482400a0019), (338,0x1baa0b003e01d60e006482e014009904401f40a0020), (339,0xd6404402000eb064830415209904381c40a00280100044018008), (340,0x10007583341920c1054826410e07102600c4050011), (341,0x1bd610488142e011007582000fa07903881a00b80500180080028011), (342,0x6f584122050b804402000f807583241820a904c82000fa07102e0140040011), (343,0x37ac20910285c022010007c03ac1920c1054826410007d02e0140040011), (344,0x1bd60bf04041d60c906082c015209904701f40e20610260100076028), (345,0xeb070030415209003e81c40a0008), (346,0x7583801820a904801f40e2050), (347,0x6df02200fe07583401920c1054826410e0700280080022005), (348,0x20910283f01d608003f81f40e805c010007802800c), (349,0x3ac1c00c105482400fa050), (350,0xdeb05802000eb070032410007c03c81740a0020), (351,0x6f582c010007c03ac1c00c905c028013208804001f00a0020), (352,0x67985582aa14809c03300a00438130050018), (353,0x7381d60cf066832411c087), (354,0xdeb0a4041217008804001d60c906082a412008003e01c40d005c0280130040018), (355,0xdeb0ab041220508003ac1820b803881700620280100060028011), (356,0x1bd6148082440a17008804001d60c906082a412008003e01e40e206802e0140040018), (357,0x8003ac1c00c105482400e2050), (358,0x4001d60e006082a4120050), (359,0x375416007c03ac1c008003f81700a0020), (360,0x1baa0b003e01d60e004001fc0a0020), (361,0x37ac29010488142f00eb064830415208003f81f00f207103401700980310140080030011), (362,0xdeb085042220908804381d608003f81c40d005c02800c0040011), (363,0x6f58520214108882440a17808803f81d60c906082a410007c03c81c40d005c0280080030011), (364,0x36441780ba05c01d608003f81f00f207103401840ba050), (365,0x1d60e006082a4120050)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 327 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x26192e095c4ac250927c90447e23e91e08ec458215906881e40c1ac0d546a63511a60d2863c3181888c005ee2b71568a5851e2871418a084fc27113589a04ba1ed0f507a03b61d00e286e82cc15f0a185082100d406903401900b905b826c12008704081ec052028 else (if page<2 then 0x4caa4591e08ee474a39d1aa8d4468a30515088b445221d0e887042ca13d0808234111f94f787b73d39e94f4079a3cb1e2cf107853bd1d84e8872738c9c60e1670a3689b24d8c6c435d1a08c8061930c185cc2861230297ecb265552a81534a8654029c945c9d44e1 else 0x6afb4eda64d22689b425a0ccf0670b31597ec9b64c3259920c8e63fb15588cc3961830bd85ac2a610306d7e4bd65e1aed9742b9f5c02dd56deb215862be95d0ae4570ab61580abc55caadd562ab05562a9153aa8652aa94d4a2a5051f28c5432a1850ba84d4009fc)) else (if page<4 then 0x93749b24d726a934c98e4b525691cc8da469232918c8c245f22e91048623ff1c28c946263031648b0c57e2bb124891c48a24312088fc43220f0fb87d43b61790a5850c1fa0e505b81d40e60650268113f41f5efa17cc3db5eb2f547783a6dcb8e1a6ca35e1aeed60 else (if page<5 then 0xac5d61eb0b565aabd4429f34f7a7ad2f6975487a3c51ce8e5470a35d1a68cf466a32d18e8af455a1ed0b284141ea0d50668314019ffcff27f73fa9e94f2a7573a89d34e826d936a9b3cd9a6cb33f99cccb263f31a981cc0a60330097fcbfa5e92e196fcb5e4fb278 else 0x56a2b4f5a6ad2568eb37599))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5241 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5241 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5241 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5241 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 52, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5241 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 308) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg308 : ∀ k : Fin 1, 5241 ≤ seedRef (308+k.val) ∧ seedRef (308+k.val) < 5282 ∧ seedMask (308+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (308+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 308 ≤ i) (hi : i < 309) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5241) := by
  have h := origin1Pg308 ⟨i-308,by omega⟩
  rw [show 308+(i-308)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg309 : ∀ k : Fin 2, 5282 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 5325 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (309+k.val)-5282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 311) : 5282 ≤ seedRef (i) ∧ seedRef (i) < 5325 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5282) := by
  have h := origin2Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5282 ≤ i) (hi : i < 5325) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5282+(i-5282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-5282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg311 : ∀ k : Fin 3, 5325 ≤ seedRef (311+k.val) ∧ seedRef (311+k.val) < 5370 ∧ seedMask (311+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (311+k.val)-5325) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 311 ≤ i) (hi : i < 314) : 5325 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5325) := by
  have h := origin3Pg311 ⟨i-311,by omega⟩
  rw [show 311+(i-311)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5325 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-5325) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5325+(i-5325)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-5325) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg314 : ∀ k : Fin 1, 5370 ≤ seedRef (314+k.val) ∧ seedRef (314+k.val) < 5415 ∧ seedMask (314+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (314+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 314 ≤ i) (hi : i < 315) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg314 ⟨i-314,by omega⟩
  rw [show 314+(i-314)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-5370) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg315 : ∀ k : Fin 2, 5455 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 5499 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (315+k.val)-5455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 317) : 5455 ≤ seedRef (i) ∧ seedRef (i) < 5499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5455) := by
  have h := origin6Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5455 ≤ i) (hi : i < 5499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-5455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5455+(i-5455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-5455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg317 : ∀ k : Fin 10, 5499 ≤ seedRef (317+k.val) ∧ seedRef (317+k.val) < 5545 ∧ seedMask (317+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (317+k.val)-5499) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 317 ≤ i) (hi : i < 327) : 5499 ≤ seedRef (i) ∧ seedRef (i) < 5545 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5499) := by
  have h := origin7Pg317 ⟨i-317,by omega⟩
  rw [show 317+(i-317)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5499 ≤ i) (hi : i < 5545) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-5499) := by
  simpa only [show 5499+(i-5499)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-5499) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5545, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs311 : i < 311
  · by_cases hs308 : i < 308
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs309 : i < 309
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
  · by_cases hs315 : i < 315
    · by_cases hs314 : i < 314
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
    · by_cases hs317 : i < 317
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
theorem osLen : os.length = 39 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 39, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<39) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<39) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8]
  by_cases h : i<5545
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5545 < 39 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5545) hj
    change Sat f (wantedMask (i-5545))
    rw [q]
    exact outGood f good _ hj
