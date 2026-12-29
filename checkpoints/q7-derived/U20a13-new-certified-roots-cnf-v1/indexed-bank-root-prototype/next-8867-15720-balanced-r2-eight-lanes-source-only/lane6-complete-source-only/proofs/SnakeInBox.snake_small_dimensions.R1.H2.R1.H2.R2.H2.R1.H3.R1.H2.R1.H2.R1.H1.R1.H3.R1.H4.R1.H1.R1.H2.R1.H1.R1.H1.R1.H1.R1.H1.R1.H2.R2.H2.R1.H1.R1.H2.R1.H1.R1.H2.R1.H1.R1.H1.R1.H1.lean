import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xcbb0248114004, 0x6520114004, 0xe005, 0x36460eb05400dc06a0300148030010005, 0x36460eb05400e006a0300148030010005, 0x148044012005, 0x148064012005, 0x37afb22d6381840b203b0100064018005, 0x4401a005, 0x4400e2050020804401c005, 0x4400a00300148080022005, 0x4400e20500148080022005, 0x22005002080a4022005, 0x6402a005, 0x34dc2ac09403ac1620910340100032005, 0x36fba6e13804d01d60c105c8264052005, 0x36460eb06601f40f20710280134060005, 0xa603300e206502e014009a005, 0x10e831814c096047022010e006, 0x4400a00200088038018008, 0xcdc04601300380100058028008, 0x37ae26704f017804001f00d0064028008, 0x8c01e40c20290100064028008, 0x4400a0030010004401c00c, 0x8f02780bc03e010007c03400e, 0x66e055427012c058023c0e004f02000c205e02c008003e00e, 0x27807c02200f, 0x28813c09600f, 0x11e00f, 0x1ac8075836c1a00a00470220098010, 0xcbb0240114010, 0x8403e011, 0x353811007583a01b00d006782e011008702400c0040011, 0x104042011, 0x184042011, 0x1550990042011, 0x3880c4052011, 0x388104062011, 0x24e08003ac1b00c104c81c4062011, 0x3881840a2011, 0x4f80fc03e017, 0x67983300b504f821c050018, 0x66e0130018, 0x184042019, 0x3645ac703081680b2019, 0x132019, 0x6f5c0f405e02e016c09401a, 0x16c03e01b, 0xcf02f814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x18404201f, 0x3f810407e01f, 0x1c006082f01700b005001fc07e01f, 0xd91e9b81fc0eb03c81c40dc06802f014009a01f, 0xa0020008203e01e00e0060020, 0x19b80880278120087038813c060020, 0xcf304401500900438140060020, 0x1ac80b003ac1c00dd068024411008704001840b0020, 0x184082021, 0x19b804f0240114021, 0x1b2307c03ac13c021, 0x22507583a01820b0054826410e028, 0x4520e806c03241880b805802a410e028, 0xd403a01700a90530290110028, 0x6798150028, 0x4b2028, 0x3c80e406a029, 0x1b2307581f40e2068028013c082030, 0x1b2307c03c01d60e00360140082030, 0xb802000f2071033814009e030, 0x1b2307582000fa071034014009e030, 0x19b8088027812008a04381c409e030, 0x5c010007103601a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x162031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x2080e406e035, 0x3c80e406e035, 0xbc02000fe07903a01a006e035, 0x3c8104072035, 0x10407a035, 0x3c81d40ca035, 0x6eac3f810007581e40ea035, 0x7a82d414a035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x5e010007903a01a00b0038, 0x172039, 0xd37690417403a, 0xbf03f810007f03d01b80bc03e, 0x2000c105e02d41600a004c8258110040, 0x2aa12704001820b004c8258110040, 0xe004001820bc05c02c0140040, 0x15507002000c105c02c0140040, 0xe004001820be05e02e0140040, 0x4e2040, 0x67982200a8048021c0a0041, 0x4081fc0e2041, 0x1e00eb07002040f2041, 0x6082fc162041, 0x192049, 0x37814409e04b, 0xeb06f036c1a00cf066831810e04c, 0xeb06e034019a0a0048823811004c, 0x7301d60dc066832412204c, 0x6b203981c4075836c12204c, 0x3980eb068033413604c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x30814409e04d, 0xb801fc0fa07103701a00a004d, 0x1f40ba04d, 0x3881b40ca04d, 0x3e81c40da04d, 0xd646a6c19c04e, 0x30817c0a204f, 0x3081740b2051, 0x36440eb04881c40c2051, 0x1a2051, 0x1b2059, 0x3f81f40f605b, 0x1b605b, 0x1f40c205d, 0x1ba05d, 0x1be05f, 0x758380126060, 0xd916b1c1c0060, 0x6b241c0060, 0x37ae0eb0700304152061, 0x36a5b2307303900cc064, 0x3f81c40de067, 0x36a5b2307581e40e2069, 0x1d2069, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x4081f40f2071, 0x4081fc0f2071, 0x1e2071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0x1d6073, 0xd9183e01d6078, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01aa07c, 0x6eac3f810007d03b01b607c, 0x6eac3f810007d03b01b807c, 0x6eac1f807c, 0x55a07c, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x3ac1bc0d806783241700a004c8238110087, 0xcc03601700a004f8264110087, 0x648244112087, 0x648264112087, 0x19907403601a00c904c8244118087, 0x1d60d806783341920b8050026411c087, 0x7381d60de067832411c087, 0x4f824411e087, 0x25c11e087, 0x6601b00b8050026411e087, 0x67827c11e087, 0x31c11e087, 0x2000f907a03a01b00b80500264128087, 0x6601b00b80500264128087, 0x66016a0a9050026412c087, 0x4f826412e087, 0x5b826412e087, 0x270132026412e087, 0x6b827c12e087, 0x7381dc0d0067832812e087, 0xcc03e41b00a9050027c132087, 0x3e20eb07403601700b00548280132087, 0x6601b00b805a8280132087, 0x6601f20d805a8280132087, 0x3300d805b82a4132087, 0x11283a01b00d006482e0132087, 0x31c14e087, 0x7201f20d70680324152087, 0x67832418e087, 0x6b832418e087, 0x6401a00a00488238118088, 0x64019a0c90580280122088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x7e039010007c83601aa0d006482e0152088, 0x7201d00d80648318188088, 0x7201d00d8068032418c088, 0xcbb652412408a, 0x7041b00b8050026412808a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x7381dc0d0067832818c08e, 0xe707281dc0de06d033c18c08e, 0x39c0eb06f033c18c08e, 0x6c01e00b105702b0150090, 0x7401e00e00688338198090, 0x7341a00cd0580280124091, 0x304142091, 0x11083ac1bc0dc06b0350134092, 0x43a0f206d03581a8092, 0x6c8b58e093, 0x2d4132095, 0x354132095, 0x1ba095, 0x8741ec0de06c035c18c096, 0x304142099, 0x6082e4152099, 0x7c8304172099, 0x2701270304172099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x36c13e09b, 0x1ba09b, 0x7781fc0e006f836819c09e, 0x49e09e, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0x6f835c19e09f, 0x6f836c19e09f, 0x7f837c19e09f, 0x1a407202d01580a5, 0x34c0e605b02b81500a7, 0x4b20a8, 0x7883041620a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x7c02000f107703b01d00b0, 0x8083c41820b1, 0x9c42020b1, 0x4ca0b4, 0x7c83d41aa0b5, 0x3ec0fe07b83981ac0b6, 0x4ce0b6, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x8083e41820b9, 0x1d60bb, 0x15509c01820bd, 0x1ba0bd, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x68832418e0c5, 0x74832418e0c5, 0x6883341920c5, 0x1c407203501980c5, 0x3d41aa0c5, 0x68833c19a0c9, 0x78834419a0c9, 0x78834419e0c9, 0x7483641a20c9, 0x7883a41a20c9, 0x1d60cb, 0x3741aa0cd, 0x3741b60cd, 0x7f837c1ae0cf, 0x7f837c1b60cf, 0x1b22d6383681ac0d4, 0x37c1ba0db, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x8083e41ee0e9, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x6df36460eb, 0x369c0eb, 0x6eab6fa0eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0xab0520266132096049c0fe, 0x37ae111, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae14d, 0x37ae161, 0x37ae171, 0x37ae179, 0x37ae17f, 0x438191, 0x448191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x44819f, 0x4421a5, 0x43a1a7, 0x4521a9, 0x4521b1, 0x4401c1, 0x4481c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x44a1c9, 0x4521c9, 0x4421cb, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4481d1, 0x4521d1, 0x43a1df, 0x4481f1, 0x4601f1, 0x43a1f7, 0x4581f9, 0x4421fd, 0x4481fd, 0x15509c04c824e, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37ae0eb07003040c2050, 0x12704001d60d806082c0132040, 0x7381d60d0067832413e087, 0x358e0e006d03581a8060, 0x1d60d8068033c1920b8050027c132087, 0x10007c83c41d60d00648304132087, 0x37afb230758380182061, 0x6f5f4280eb030816c05201f00a0044018008, 0x36440eb06d034014009904b824411004c, 0x6c882680f807803ac1a00c906082a013209103801840b204c, 0x3539948075834019e0c906082a0132091, 0x6c881d60d006783241820a804881e00e0019, 0x6f5c2000eb0700324182061, 0xd6403ac1900c1049021c0c2051, 0x6f5c1d60e006082640c2011, 0xdebeeaf6a1b2207f03f01d60c105002000c205902880a4032011, 0x6f5f3cc0e0054026010006102e0160040005, 0x6f5c1f20eb07003040c2011]
def ts : List Step := [⟨0x37ae0eb07003040c2011,52,0x2c800c80aa00df00b605b0003802c02da01fc04b80fc01f6022c0ae008f012005b800b000d005405ac0028008004e008809200f7022c02440ad811c0002054c021011902ac0560042809a02d205a804d81180186033c0ab8155023405640b1815d⟩, ⟨0x36440eb06802e01400990470220098010,20,0x26602f0097816501a402e800e806a018a01c00aa811a003c05480a9811902ac05600ac80c3⟩, ⟨0xd9104041f20eb070034019c0c90608264098010,38,0x8700d302140374036006b022605280a20140014004c409900a501460290053817001b403f807b01570198027804d8118018a01c00aa811a003c05480a9811902ac05600ac80c3⟩, ⟨0x6c8826810107c03ac1a00c906082a013209103801840b204c,23,0x2f40b2813302160348097806b0176032c077016600f8033c0ab80cc013c026c08c00c300e005640aa811a⟩, ⟨0x1bd7d6409602020eb07003401920a0049024410e06102f0160098020,22,0xc80ef0064032c051801c00d601a801d81250254048008b8153023205580ac009a013c01c00aa811a⟩, ⟨0x37ae0eb0700304132061,41,0x1700146035c019003300c400d001e017302e405c4039007800ee059c09380e7010a01ec0b480cc00f4027800f016f02a4054c08c815602b005a804d81180186033c0ab8155023405640b1815d⟩, ⟨0x6f5f3702ac1550a404b009e03f81e80bc05c02d814409e04c0100064028008,11,0xd400c0062003601c40170015005e00c806f0125⟩, ⟨0xdebec8852010107c83ac1b00c906082a012207002f01700b60510278130040019,71,0x3801a803600b801a0017002f0060038007300890024030005700b9027c050409c8136021c04c0097812e021403e406e00ba00d4028c0ba807d012e026408e8121011603f407f00fa01ec049809680eb02240470090011702ae039c03d800202a60268066009e01360018021011902ac056000680010230030c062807002b2055408d007e⟩, ⟨0x1bd70758380182061,102,0x2d0014006c00a002e0068005c00bc01800e001cc004805700a3020004380ba80ec027c04e409b010a00fa0530098012e00de01b8036806b0132025c09080c40176032c07e00fb01dc022c047809002ec01f8016007900f803140b9807000e401e003b8168002c0034003002b005405d004f007a019800780b7809a02d205a80a9004202a604640010156013600040ac00cf023005640b1807b02ba039c0428110024804b407580c30224045808a01090122048008b815b0238055c0aa811a⟩, ⟨0x2000f907403541920c605c0280132087,9,0xbf0284040c09a00a80152034404f80da⟩, ⟨0x6b1c1fe0e006f835019e060,3,0x580086010d⟩, ⟨0x19907403901b00d4066032418c088,6,0x5f81020284050009a0132⟩, ⟨0x14008003e41d60e0068833c1920c10548264120060,55,0xe0027803500a6019004c806202f200980a88058013800f401900de009a03c005a00a5013a02cc0bd0178011402e0083010401d403ac07b8111023c048008b815a0106055c0aa811a003c035004f809b018205480a9811902ac056004200820186035806d00e9⟩, ⟨0x19b808804001d60d8060827813209004381c409e020,6,0x13003901bc00780a900c3⟩, ⟨0xcdc04402000f907583241880c10548264124090038814009e020,51,0x198018006201b60544067004e01e200cc02b00e50034010400b80b9016c029c07a004c017e05380200142027404d809c0135026804c4099009d015605f000580ea0222045809001170010007800000d4013e026c06081520186035806d00e9⟩, ⟨0xd91e6e022010007c83ac1a20cd064830415209904902400a004f,40,0x1e402e407000e101ea02fc030814e028405340610135026804c406800f8013a03c0031003d004600840be808a02020414089011e0240045c00f00d4013e026c06081520186035806d00e9⟩, ⟨0x19b808804001f20eb06883301920c10548264124090038814009e020,16,0x2f405e004e80ff02f805f408880d4013e026c06081520186035806d00e9⟩, ⟨0x2000f107583a01b00c105c02a4132087,6,0x5880ed01d0045008a80d4⟩, ⟨0xdeb84001f20eb07003441920c10548264120050,34,0x4e8133007a05200bf80ca011406000bf007702f603a40918128023c020c0ab81550234035004f809b018205480a9811902ac0560042008202ee030c06b00da⟩, ⟨0x36479b808804001e00eb06c03041700a804c82401100870280100052005,22,0x9d80c90268017404e80ab01e000f4011800b011403a8075811e003c054806180d401f001880900117⟩, ⟨0x679822010007583601820a804c824010e0500278080018008,11,0xcc0af001a0098004c01d001e02a4054c0618063⟩, ⟨0x6f5c2000f907583801a20c90608264120050,49,0x570006018402600c202bc034001980f0009c00f400f8023030601dc083018201f0018800280630084060406d00d6024603a809001170106055c0aa811a0010007800000d4013e026c060815202a604640ab0158010802080bb80c3⟩, ⟨0x6b1c55825812706601c00df06c033c1700a9050026410e060,9,0x12202f203cc07800d1016802c80548110⟩, ⟨0x1bd708003ac1c00d806783301920c105482781320790388140040011,54,0x438086013200dc00881790100025004b014f02640614040809c013000700080017004c00c806f01290222044808a011702b4002006a009f0136030406a80700110047c08b008302ae055408d0043001600000a90153023205580ac0084018602080bb8123⟩, ⟨0xdeb84001d60e006c033c1980c906082a41320790388140040011,47,0x218008808700e801cc04a009902c0053c07200e301c404c804e009d014c0618094812b0222044808a011702b4000006a009f013603040a90153023205580ac00820186035403800840110047c08b008302ee055c0aa811a⟩, ⟨0x6c8c332100075836c1980c105c02800f20710280134022005,13,0x60004a01300080095027c053c09a81320228048008b815a⟩, ⟨0x1b230e784001d60e806d83301820a904c821c0f20710280134050005,10,0x8004c012a00fc0a78147028c045008b815a⟩, ⟨0x37ae10007583a01c00df06d835019e0cc06082a4132079038814005001f,43,0xfc0a8004c012c012803a007500220218043808d006e02640878179010204a409581110224045008b815a0000026c060815202a604640ab01580104030c03800840110047c08b008302ee055c0aa811a⟩, ⟨0xdeb84001d60e8070036c1a80cf06603181820a904f02641100790388140040011,33,0x5e0098002400b80a4003803200c5003201bc048008b80080312002c091807001360304000015202a604640ab01580108030c041008302ee055c0aa811a⟩, ⟨0x37ae10007583801a20cf064830415209903c8140040011,35,0x28807180a6031606240b0010701b203600c3800b0246000004f80b8013603040a90153023205580ac0082018601c0082008401140418041817702ae055408d011e⟩, ⟨0xdeb84001d60e0068833c1920c10548264120050,56,0x2c002500710010018e05140a1814f00980620098813200bc02a805580a6006603c001e801f004600840c6008a00e002e008301040228045408f0120022e0568000001e01a8027c04d80c102a4054c08c815602b0021004100c301240610041817702ae055408d00d5⟩, ⟨0xd9186642000eb070034419c0c105c0280120079038814009e011,20,0xc0009402600480118024c065013e0292053c09a81340264048008b815a011c022008f8116⟩, ⟨0x6c8f37011008003e01d60e006c034419c0c105c026412008804381c40a004f,9,0x17c007c02740c7001e02a4030c06a0092⟩, ⟨0x36479b808804001f00eb07003601a20ce0648304152099048021c0a004f,7,0x600084008a031e047804f80d5⟩, ⟨0x4001d60e806082a413208703880c4050011,9,0x13d00c000fc012804c0240045c06a00d5⟩, ⟨0xdeb86602000eb07403801820a904c82400f207102c014009e020,50,0x2a008600b2011c029006500c4054402680f0006600a400d0039002e06440058123025604b007500eb01ee04440890120022e026c0608008003c00000a90153023205580ac008401860208016808e0110047c08b008302ee055c0aa811a⟩, ⟨0x6f5c2000eb07403801a20ce06082a413209003c81c40b0050,28,0x15402ac078003d004606480c70120022e020c0ab809b0182020800f015202a604640ab01580186035006a807702aa04680420177⟩, ⟨0x6f5c2000eb07003441920c10548264120050,42,0x30000c027e00fc0a6014b01da03a00450193020e01f00c80077031a03540918114022a047809001170000026c0608082003c05480a9811902ac056004200c301a802480c2008302ee055c0aa811a⟩, ⟨0x364611007582a00f207102800a4022005,10,0x20044009c008c012000b0240045c0040005⟩, ⟨0x10007883ac1d00c105c02c0140040,10,0x9f814c00be03b408a011501f001880900117⟩, ⟨0x37ae10007583801a20c90608264120050,43,0x10022004e004600280260196021002280ca800f00c400140318042032802480c20123024e047809001170236020c0ab81550234026c0608008003c00000a90153023205580ac0084018602080bb80d4⟩, ⟨0x6a7022010007583a01b00d006783241820b804c824010e071,14,0x100026007a03780b0801e02a4054c08c815601860350033809f⟩, ⟨0x22010007c83ac1c00d0064830415209904801800a0020,53,0xe001e400c001880db02c003d405f00b7029c05080a6801a003804d409a0131002e02c0055819102f8002c0890008003c000006a009f026e02d403b8198011405880418157023c03a406d00d5013603040a901530232055804100c302b0055408d0084⟩, ⟨0x11008003e41d60e006803241820a904c82400c0050,38,0x7900f5016e0380070814e028405340308135026804c407c00b000c400f40108199027a02d407480da0224048008b809b0182020800f015202a604640ab01580108030c06a00d5⟩, ⟨0xdeb84001d60e006c034019e0c906082a41320790388140040011,23,0x5c00e0026014203780c381610246026c0608008000005480a9811902ac056004200c3010405dc06a00d5⟩, ⟨0x1babd3709383f81c00bc04001d60c105e02e014009f03c81c40d0040,13,0x51011a015404c804e00ae03840a8806100c403a80900117⟩, ⟨0xdd5e9b849c1fc0e005e02000eb06082e014009f03c81c40d0040,5,0xf8033801880900117⟩, ⟨0x1bd70fe07002000eb07003041700a004f81e40e205002780c0040011,41,0x11010001c004300960126011c0228065033a00cc00d0017024604a4095812c0222044808a011702b40020000015202a604640ab01580108030c041008e0110047c08b008302ee055c0aa811a⟩, ⟨0x1bd708003ac1c00d8064830415209904801c40a0020,37,0x60004a01300cf013e029e04d4099009d02f801dc0cd8120022e007806a009f013603040a90153023205580ac00840104030c06a80920334065c091808302ee055c0aa811a⟩, ⟨0xdd5e9b84ca1cf0bc04001d60db054828013208703c81c40d0058,19,0x16002800ac00b202300550055012a04cc0a78147028c03a807580f70228045c02700f0⟩, ⟨0xdebeeaf4dc24e08003ac1b60d006783181820a904c822010e07903881a00b0050020008002200c,16,0x2e013000e005e018c02bc0d0015100c4048c09601150212048008b80d4⟩, ⟨0x22010007c03ac1c00db068033c18c0710300140082011,39,0x4340348070013201d80258095029e0518063001c008c00240128114022a045c084815a0000026c060815202a604640ab015801080208061808e0110047c08b00920106055c0aa811a⟩, ⟨0x37ae10007c03ac1c00d606a034019e0c906082a413207102c0140040011,41,0xbc01a404cc0668147028c036c071815f015603780d081a20170048c0ad00080000035004f809b018205480a9811902ac0560042008201860354044011f022c0248041816002ae055408d0177⟩, ⟨0x37afbabd3704001d60db06082e013c099048022010e07903881a00b004f,32,0xb2023002a8050012a013802c014f015a02b009e006200bc0180012804c00920378091812c01d403ac07b81140240045c00f015202a6046406180d4⟩]
def os : List (Nat × Nat) := [(367,0x37ae0eb07003040c2011), (368,0x36440eb06802e01400990470220098010), (369,0xd9104041f20eb070034019c0c90608264098010), (370,0x6c8826810107c03ac1a00c906082a013209103801840b204c), (371,0x1bd7d6409602020eb07003401920a0049024410e06102f0160098020), (372,0x37ae0eb0700304132061), (373,0x6f5f3702ac1550a404b009e03f81e80bc05c02d814409e04c0100064028008), (374,0xdebec8852010107c83ac1b00c906082a012207002f01700b60510278130040019), (375,0x1bd70758380182061), (376,0x2000f907403541920c605c0280132087), (377,0x6b1c1fe0e006f835019e060), (378,0x19907403901b00d4066032418c088), (379,0x14008003e41d60e0068833c1920c10548264120060), (380,0x19b808804001d60d8060827813209004381c409e020), (381,0xcdc04402000f907583241880c10548264124090038814009e020), (382,0xd91e6e022010007c83ac1a20cd064830415209904902400a004f), (383,0x19b808804001f20eb06883301920c10548264124090038814009e020), (384,0x2000f107583a01b00c105c02a4132087), (385,0xdeb84001f20eb07003441920c10548264120050), (386,0x36479b808804001e00eb06c03041700a804c82401100870280100052005), (387,0x679822010007583601820a804c824010e0500278080018008), (388,0x6f5c2000f907583801a20c90608264120050), (389,0x6b1c55825812706601c00df06c033c1700a9050026410e060), (390,0x1bd708003ac1c00d806783301920c105482781320790388140040011), (391,0xdeb84001d60e006c033c1980c906082a41320790388140040011), (392,0x6c8c332100075836c1980c105c02800f20710280134022005), (393,0x1b230e784001d60e806d83301820a904c821c0f20710280134050005), (394,0x37ae10007583a01c00df06d835019e0cc06082a4132079038814005001f), (395,0xdeb84001d60e8070036c1a80cf06603181820a904f02641100790388140040011), (396,0x37ae10007583801a20cf064830415209903c8140040011), (397,0xdeb84001d60e0068833c1920c10548264120050), (398,0xd9186642000eb070034419c0c105c0280120079038814009e011), (399,0x6c8f37011008003e01d60e006c034419c0c105c026412008804381c40a004f), (400,0x36479b808804001f00eb07003601a20ce0648304152099048021c0a004f), (401,0x4001d60e806082a413208703880c4050011), (402,0xdeb86602000eb07403801820a904c82400f207102c014009e020), (403,0x6f5c2000eb07403801a20ce06082a413209003c81c40b0050), (404,0x6f5c2000eb07003441920c10548264120050), (405,0x364611007582a00f207102800a4022005), (406,0x10007883ac1d00c105c02c0140040), (407,0x37ae10007583801a20c90608264120050), (408,0x6a7022010007583a01b00d006783241820b804c824010e071), (409,0x22010007c83ac1c00d0064830415209904801800a0020), (410,0x11008003e41d60e006803241820a904c82400c0050), (411,0xdeb84001d60e006c034019e0c906082a41320790388140040011), (412,0x1babd3709383f81c00bc04001d60c105e02e014009f03c81c40d0040), (413,0xdd5e9b849c1fc0e005e02000eb06082e014009f03c81c40d0040), (414,0x1bd70fe07002000eb07003041700a004f81e40e205002780c0040011), (415,0x1bd708003ac1c00d8064830415209904801c40a0020), (416,0xdd5e9b84ca1cf0bc04001d60db054828013208703c81c40d0058), (417,0xdebeeaf4dc24e08003ac1b60d006783181820a904c822010e07903881a00b0050020008002200c), (418,0x22010007c03ac1c00db068033c18c0710300140082011), (419,0x37ae10007c03ac1c00d606a034019e0c906082a413207102c0140040011), (420,0x37afbabd3704001d60db06082e013c099048022010e07903881a00b004f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x30015d8ada5572a214009fe4f326313089784a824b125091248722c114c88443c20f90487ec3d11a60d0067c3361988cc065e32b1940c8063c30617f8b805962c7137075c39c1cd0d905b829212d08d037018c0b805802b813409304701f00ec04c02580a4050027 else (if page<2 then 0x5672b0d578aab529a8fd458a10506a7a93d09e74ec27513a69cf4e2a70d37c9bc4dca69534697f4b9a3dd1c68da466a3251788b745aa29d14c87e41b20b10167cf3e69ec8f4c79f3c49de8ede76c3b59da4ebc72c3811bfcdf26f33781ba0dce63c3139898c22605 else 0x6c83631af4d796bab59dabad5c6abb549a88d436a13501a7cd3c69cb4d1a64d30697b4a9a52d286883435a16d0a6833415a06cfc67a33c59c4cda66232d5934c6f636b1958c2c5f62eb089818c016002ff57eebf65f9afc9752ba35cbaddd6c2b445a1ac8d5ecae1)) else (if page<4 then 0x87443961c90e3871438617f0be857c26a12309083f41ee0e906782b412608103b81a4075ff8fe47ee3ef5f52f777babdd1ee2f6d7b33d8dec2f587a73cbde5af2c7933c91e36f16775bb75d9eecd7593a7dd2ae75731b989ca4e28713b88dc0ede76f0b72db94d93 else (if page<5 then 0x9b64dae6d33689a34d0266f332996ccae653328993cc9a64b31d98dcc6660d2f196f4b1654b284935495e48923d918487643721790547f23f71fa8fcc7de3eb1f38f947c63e11ef8f747863b31c08d245e22c71618a8c542285127892c48e24311f880c3ea1e10ea else 0x59a2ccf666b32d97ecbb653b275932c97641b1bd82eb51579a73d1ce8b7438a1bd0d285b429a14509e84b421a0c505a7db3db9ed4f4678f3c09dece767293939c6ce327173869c04df26f736e))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5182 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5182 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5182 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5182 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 29, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5182 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 349) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg349 : ∀ k : Fin 2, 5182 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 5241 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (349+k.val)-5182) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 351) : 5182 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5182) := by
  have h := origin1Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5182 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-5182) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5182+(i-5182)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-5182) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg351 : ∀ k : Fin 1, 5306 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 5370 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (351+k.val)-5306) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 352) : 5306 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5306) := by
  have h := origin3Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5306 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-5306) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5306+(i-5306)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-5306) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg352 : ∀ k : Fin 2, 5424 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 5567 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (352+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 354) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5424+(i-5424)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-5424) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg354 : ∀ k : Fin 1, 5629 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 5683 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (354+k.val)-5629) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 355) : 5629 ≤ seedRef (i) ∧ seedRef (i) < 5683 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-5629) := by
  have h := origin7Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5629 ≤ i) (hi : i < 5683) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-5629) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5629+(i-5629)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-5629) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg355 : ∀ k : Fin 12, 5683 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 5737 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (355+k.val)-5683) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 367) : 5683 ≤ seedRef (i) ∧ seedRef (i) < 5737 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5683) := by
  have h := origin8Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5683 ≤ i) (hi : i < 5737) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-5683) := by
  simpa only [show 5683+(i-5683)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-5683) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5737, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs352 : i < 352
  · by_cases hs349 : i < 349
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs351 : i < 351
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs354 : i < 354
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs355 : i < 355
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9]
  by_cases h : i<5737
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5737 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5737) hj
    change Sat f (wantedMask (i-5737))
    rw [q]
    exact outGood f good _ hj
