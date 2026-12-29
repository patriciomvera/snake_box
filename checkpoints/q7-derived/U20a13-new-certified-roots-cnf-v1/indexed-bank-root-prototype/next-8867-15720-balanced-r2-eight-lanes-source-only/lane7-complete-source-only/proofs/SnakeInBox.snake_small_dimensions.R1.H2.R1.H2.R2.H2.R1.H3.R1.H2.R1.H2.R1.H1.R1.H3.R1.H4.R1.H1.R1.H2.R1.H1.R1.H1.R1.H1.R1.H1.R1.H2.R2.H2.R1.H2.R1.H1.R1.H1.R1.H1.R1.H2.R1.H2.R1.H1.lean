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
def ws : List Nat := [0x6520114004, 0xe005, 0x82416a05c02200d404001a00a0030010005, 0x22208003881940a003000a0030010005, 0x4440e406a02c014009204400a0030010005, 0x4441d606802c014009e04900a0030010005, 0xb083ac1cc0e403401680b00500248048010005, 0x1a6e132870423010007c83ac1920b805802a410e0280100064010005, 0x4600b00380100064010005, 0xc8044012005, 0x148044012005, 0x114012005, 0x8801c40a004100c8044018005, 0x3ac0b005002481100700350100064018005, 0x4401a005, 0x4400e2061018004401c005, 0x4400e20500148080022005, 0x26005, 0x6402a005, 0xd402a005, 0x11402a005, 0x5300fa071028013402a005, 0xcdc04601300790248104040005, 0x3539a6d0a403200f20580280134052005, 0x10a05f02980eb04001f40e205002680f0060005, 0x26812408a005, 0x32812408a005, 0x208028013804001e0088030010006, 0x32ec0900090040014006, 0x21c04e017007801e006, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x1ac808c04001e20eb06803241820a9043810004001900a004401e008, 0x27013204600b002000c805001e008, 0x4400c204d0178080022008, 0x4600b002000c8058028008, 0x8c01e40b00350100064028008, 0x4600b00380100064028008, 0x46006e035010007c032008, 0x5200ce0580280124088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0xa401e40ce058028013c092008, 0x35380eb0640248120009, 0x8140d404101d00c402200a, 0x42005a01d007803600a, 0x42206a01d00b805800a, 0x1d600b, 0x4400a0030010004401c00c, 0x8240b803c010006802800c, 0x1bd6dd488240b803b010007c02800c, 0x10481840b603c01d808002800c, 0xa601b00b8050026812808800c, 0xa603300d805c028013408800c, 0x27807c02200f, 0x93c02e00f, 0x2f807c03600f, 0xc405e00f, 0x2f813c09600f, 0x37817c09e00f, 0x93c0be00f, 0x11e00f, 0x184042011, 0x4001d60e806082a413208703880c4050011, 0x3880c405a011, 0x3880c405e011, 0x33cc1c0080030416a0a00388100062011, 0xb0038010007103081700b0011, 0x1c80dc032017, 0x5600f005902b0150090018, 0x66e0130018, 0x3c80e406a019, 0x3645ac703081680b2019, 0x132019, 0x16c03e01b, 0x1ec07601b, 0x17c0b601b, 0xcf02f814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0x66e013c01e, 0x49e01e, 0x6c8b58e16007002000c205a02c014004001f, 0xb003800fe06102e014008201f, 0x30817c09e01f, 0x30817c0b601f, 0x3f81840be01f, 0xbf02000fe07a03b01b80c201f, 0x19b80880278120087038813c060020, 0xb0038010006102d814009e020, 0xcdc04402000f907583241880c10548264124090038814009e020, 0x3538110075832013c092048014009e020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb003800fa07903081600a0020, 0x1b22d6385801c008002f01700a0020, 0x34dc11807582d813c098048021c0b0020, 0x5a00f00690330190090028, 0x10007883ac1d00c1054826410e028, 0xab03820fd07c83ac1d00c105802a410e028, 0xd403a01700b00548298110028, 0x4b2028, 0x3c81a4092029, 0x1b5007581c40d2029, 0x1a1405702b005c02c, 0x5c0100071036019c0a0030, 0x5c010007103601a00a0030, 0x5c010007103701b00a0030, 0x608104072031, 0x162031, 0x4ca034, 0x1f407a035, 0x34dc0ba05b02b8158036, 0x4ce036, 0x9940ea039, 0x2f40fa03f01ec0b403a, 0xd37690417403a, 0x7a03b, 0xbe03f010007d03a01c409a03c, 0xbe03f010007d03d01d00b803c, 0x1f408203d, 0x15509380fa03d, 0x12704001d60de0678304160099047022010e040, 0x2000f106082d41520a004c825810e040, 0x3e41e20eb06082a4140040, 0xe004001820bc05c02c0140040, 0x15507002000c105c02c0140040, 0xe004001820be05e02e0160040, 0x4e2040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x1bc0ce047, 0x1dc0ce047, 0xd4e69b4190048, 0x3c81840b2049, 0x3c81a40ca049, 0x3c81a40ce049, 0x192049, 0xd646a6c3980eb06e031011804c, 0x3980eb068033413604c, 0x3980eb068033414204c, 0x7301d80d0066832818804c, 0xd646a6c19804c, 0x1560aa8520270133096049c04c, 0x1840ba04d, 0x3e81c40da04d, 0x93c19a04d, 0xd646a6c19c04e, 0x30817c0ae04f, 0x33700eb06082e01600a0030817c0ba04f, 0x3f81840be04f, 0x5801c008003081780b0050, 0x35380eb06402400c2051, 0x1b22d6381680ac054, 0x1840ba055, 0x1aa055, 0x17c0b2057, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x3f81f40f605b, 0x1af6d6383581a805b, 0x1f40c205d, 0x1be05f, 0xd916b1c1c0060, 0x4081f40e2061, 0x4081fc0e2061, 0x4081f40f2061, 0x4081fc0fa061, 0x21403901a80cc064, 0x36a1b2107303900cc064, 0x1d2069, 0x1d606b, 0xdd507c02000eb05802a40f0070, 0xdbe6d3c1e0070, 0xdeb6dec1ee0f205b81f80f0072, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1f2079, 0x7f02000fd07c83ac16a07c, 0x37ac1fc08003ac1b807c, 0x7f02000fd07d03b01b807c, 0x3f810007e83d01d607c, 0xdeb6ea41f807c, 0x55a07c, 0x2000ff07d03b81b80db065030413e07e, 0xff04001fe0fa077037817c07e, 0xdeb6ea41fc07e, 0x202081, 0x6520114086, 0x3ac1bc0d806783241700a004c8238110087, 0x3fe0e807203601a80c905c0264110087, 0x548264112087, 0x6482a4112087, 0x1d60d806783341920b8050026411c087, 0x7381d60de067832411c087, 0x67827c11e087, 0x3ac1bc0d8068033c1920b80500264124087, 0x2000f907a03a01b00b80500264128087, 0x4f826412e087, 0xcc03e41b00a9050027c132087, 0x2000f107583a01b00c105c02a4132087, 0x11283a01b00d006482e0132087, 0x5b82a414e087, 0x7201f20d70680324152087, 0x6b832418e087, 0x6601b00b80500264128088, 0x12c06a01d00b805802a414c088, 0x7201d00d80648318188088, 0x1d608b, 0x12a08d, 0x4500f206d03581a8092, 0x6c8b58e093, 0x2d4132095, 0x304142099, 0x6082e4152099, 0x7c8364192099, 0x49e09e, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0x7883041620a9, 0x7c83041720a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0x4ca0b4, 0x7e83e41ea0b5, 0x3ec0fe07b83981ac0b6, 0x4ce0b6, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x6883341920c5, 0x6a83341920c5, 0x1c407203501980c5, 0x3dc1ae0c7, 0x68833c19a0c9, 0x78834419a0c9, 0x78834419e0c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x1d60cb, 0x78834419e0cd, 0x3f41ba0cd, 0x1b22d6383681ac0d4, 0x7e83e41ea0d5, 0x3f41ba0db, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x5560fa, 0x55a0fc, 0x40a10f, 0x408111, 0x410111, 0x418111, 0x422111, 0x42a111, 0x432111, 0x410119, 0x41a119, 0x420119, 0x422149, 0x41214d, 0x42214d, 0x42a14d, 0x41a159, 0x408161, 0x410161, 0x418161, 0x420161, 0x42a161, 0x430161, 0x41a169, 0x428171, 0x40a17b, 0x41217d, 0x40a17f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43a19f, 0x44a1a9, 0x4621c1, 0x4421c5, 0x44a1c9, 0x4521c9, 0x4421cd, 0x4521cd, 0x45a1cd, 0x43a1cf, 0x4521cf, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x44a1f9, 0x4581f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4601fd, 0x4501ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3645af7, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0x1ac814804402020f907583241820a904c821c0e204c0100044010005, 0x1ac80cc84402020f907583241820a904c824010e07102600a004000c, 0xab05202580cc03f81b00b80548280132087, 0x7381d60cf066832413e087, 0xdeb83ac1c00c1, 0x2000eb06c030415209904381c4062011, 0x3ac1c00c806082a4120071, 0x1baa10887301e20eb03401600a004c0248050018008, 0x3e41d60e00640304152090]
def ts : List Step := [⟨0x337011804c01e40b0049010003c010005,7,0x84036807f0048004800b0046⟩, ⟨0x375421108003c41d60b003c81a00b00500260124018008,30,0x8080e401260500015013a0154058800d00140050041c0840109021405500a901590164042c0598000021a034c047015502ae0540087811d⟩, ⟨0x6ea842210007883ac1820a904c81e40b00500260124018008,9,0x6100ca02ac0b280bf021a055c06980df⟩, ⟨0x36a016107581fc0fa07903401840a0049017003c010005,26,0x2b001d0108020c01500aa0140006801480060050041c084015402a40540087800100220218053812c0226048808e8125⟩, ⟨0x7883ac1c00c105481f40f20500260124022008,43,0x2a4043808802ce02f407a016602c800e400f001f0236045c0930124024a017405600b102b004400ac80b2021602cc0a7010e02a2054c0aa800e00000434069803e010c02900ab815a02be05480a8010f⟩, ⟨0x1b2208c03ac13007903401600a004f0248080022008,14,0x2801e00240590023014e021c05440a98155001c000008680d3⟩, ⟨0x3c41d60e006082a40f20500260124022008,53,0x95012e0170040807c01b203600b481250238024c0b28101015603900728134027e05240a400b6020403c007980b902d00238084810a016202cc0ac011002160538087015102a605540070000021a034c01f00df010c02900ab815a02be05480a8010f⟩, ⟨0x1a9c0b084001e20eb064030415208703c81600a004d0100044010005,18,0x55806102c800a000b801e0236047408b8124024a05380870151001c0064042810f⟩, ⟨0x3ac0f205802801240880350100064018005,2,0x68047⟩, ⟨0x4001d60e00640304152090,69,0x5a0126032403c807a01840360023016c007800f400f000400260398036814c00fe028c04080ba00b6017002e816b0158044408600bf001c00f806f8086012000640b500b002c6056005701610164042c05981100056035804c00a402a4054000e0001005e05340a7010e02a20044042815302aa043c000010d02ae05680af80d3⟩, ⟨0x1d60e00640304152090,49,0xa9010e009c014011d024c049402e00be02da0064048016a010c02c00b180ae02c200ac04c00850158056008800b2021602cc06b003e00380004017814d029c04380a8815302aa0044000010d01a602900ab815a02be05480a8010f⟩, ⟨0x6c882c00eb07002000fa05b0280050022008,21,0x780062006c028004c00a8016002f0111021800040070000021a034c01f00a2014805480a8010f⟩, ⟨0x36440eb07001f40e205b0280050022008,22,0x198074005c0104020001f022e048c092816f015800bc0070000021a034c01f00a5014805480a8010f⟩, ⟨0x8003e41d60e006082a412007d0388140032008,58,0x6e0042009e001c0730032004200b803f8041008001b00060010003c007c08d81170248048c092805c009005c005280ac016202cc0ac0110021602fc007003e00380004017814d029c04380a8815302aa00440b700e00024000008680d3014402900ab815a02be05480a8010f⟩, ⟨0x8003e41d60e006082a412007d0280130032008,60,0xd6002000f811b022e0490092805c00900208050807b01f00338046008d026c04e009f013d01ca03f006f80ae02e20288084810a02000440059010b0166055805f800e007c0070000802f029a0538087015102a60044000010d01a602900a900e102dc02380aa815702b4057c0a8010f⟩, ⟨0x6c8b58e1f80e404001fa0f906683241700a904381840b2019,13,0xf701a4033807d00a1020803b40760048013a055806180e1⟩, ⟨0x6c8839c160075838019a0c904001600a0020,22,0x49815e0128013c04c80510134027804b805c014805480a8010f017e0434069814e021c05440a98155⟩, ⟨0xdeb0ab05201f808003f41f20eb07403241820b804c024010207103081600a004c,54,0x8011700c80470047805f01b602ec0748103015e03fc07f00ee01d8039c073014c017a01fc053008002140400088810c016202cc0ac01100216054805f803e00380004017814d029c04380a881530022000008680d301680408047015502ae05680a8010f⟩, ⟨0x8003e41d60e006082a41300900388140098008,66,0x3780cd0088018c03600080046004000f811b022e0490092817402ea038807180ef020c003801f001c000200bc0a68011018603840090000017404ec0a2813302e6050c09b0147016c040805c8172016202cc0ac0110021601180a7010e02a2054c047015501c005b805f810d01a602900ab815a02be05480a8010f⟩, ⟨0x4001f20eb07003041520980480140098008,29,0xdf015a02b80bb013f029002d808100b902e401180588158022002c808580b3029c04380a88153016802380aa815702b4057c0a8010f⟩, ⟨0x2220eb07001ec0c205c02d014008201b,11,0x148039002d009604300178117025404500938119⟩, ⟨0x9942220fc07582000fa074030817c0b404400a0044010005,19,0x154039002d009601d8001006e01cc01b4086002f001c00f808b812a022804ac08a80a2⟩, ⟨0x364411107e03ac1c008003e81d00b40500220050022008,25,0x17800ec00c403b807f029805e4089011102180038000010d01a604ac08a805e014400f8052015202a0043c0938119⟩, ⟨0x36440eb06f036019e0cd06482e0140099,9,0xc701f603580a90150021e02fc08680d3⟩, ⟨0x2c015808003ac1d00e006c03341920c105c026411007d03c01c40a0020,43,0x2f006f00bd009e0258029809302f6030404d80450138028c02f005c014a0288083810a021802c405981580220042c052015202a0043c05f810d01a60538087015102a605540ab815a02be022402480d8⟩, ⟨0x2000f907583801820a90480140098008,59,0x22806a00f701a004e4066012f0290051c05b0102017205f009381210232045800f8160015c032c06d00d802ee02c40ac01100164042c059800e007c0070000802f029a0538087015102a6004400000a402a4030c05f810d01a602d007000e102dc02380aa815702b4057c0a8010f⟩, ⟨0xd910ab01d60e004001f40e20500260064022008,32,0x11e01c001b804400fe019000400230018004000f011b022e04900928043009005c00090111021804180070000021a034c01f00a2014805480a8010f⟩, ⟨0xf907583801820a90480140098008,54,0x49817b012c028c02f01270232056c06d00d8008c05f805100ae017a02e408900f201ec03d405f017d0162056008801060164042c05980bf007c0070000802f029a0538087015102a60044000010d01a602900a9016e01c002380aa815702b4057c0a8010f⟩, ⟨0x6b2022010007c83ac1920c1054826412409004381c40a004c018008002200c,38,0x6e80e8009c013407680ce0116051009b8142026404e00988130025a04b807b80ca019200d802c80570126031001e803002100538087015102a60380070808e02a0043c06c00da⟩, ⟨0x10007c83ac1c00c105482400a004c,63,0x22806a00f701a004e4066012f0290051c05b0102017205f00938121023204580c0003f015c01840588158022002c808580b301ac003801f00a402a4030c05f80b401c003840470150021e002806c00da008c00240bf801c000200bc0a6801100000434069814e021c05440a9815502ae05680af816e⟩, ⟨0x7c83ac1c00c105482400a004c,59,0x24c0bd809601460178093811902b80288057015d017a02e408900f201ec03d405f018101b403600230064001200280bf808e0162056008801060164042c05980bf001c00f800e0001005e05340a7010e02a2054c0aa80110000043406980a402ae05680af815202a0043c0b700e0⟩, ⟨0xdeb04402000f907583a01820a904401f00e20610280134032011,56,0xde033401300d1023404cc0190147009e02d403980dc01cc01b40a7807d0298019c031007f00c8010003600220018004000f80e201c603bc088810c017e0538087015102a60554007003e01c002400090009000004340ab815a01a602e805c80b101660560088010b⟩, ⟨0x5802000eb070032418208002e0140040019,38,0xa5013c0178031406f00c6009e02f40498054013e016002400a300b80178085010c016202cc0ac0110021602900a90150021e02fc08680d3029c04380a8815302aa055c0ad015f⟩, ⟨0x37ac11808003e41d60e805c02040f80710308080032008,39,0x1100378008004603ac04e80ee01d8050c0a380e7016a03980a600bd00fe029804000e201c603bc088810c02a2054c0aa8012000004340ab815a01a602e805c80b101660560088010b⟩, ⟨0x2000f907583801820a904801c40a0019,37,0x184024e061408d8119022c060c0b8803e018602fc07000e102dc02400c100a402a40540087800900380004017814d029c04380a8815302aa0044000010d02ae05680af80d3⟩, ⟨0x5802000f907583801820a904801f40a0019,72,0xb6012001c004a003c00c408b811a02380098036806f029601e0075004f01b601f806e00f1017a01ec03f80a80104061007100e301de044408600b102b0003801f016e01c002400c100a402a40540087801200120070000802f029a0538087015102a605540088000021a055c0698134028202b406f80ae0164042c0598110016806180ad015f⟩, ⟨0x82440a0eb03e81840b6041018805002200c,6,0x19802c00ee02b0017803e⟩, ⟨0x1ac808c04001f20f107583241820a9043810004001900a004401e008,13,0x360126013c07e80dc004001ec0a8010f029c04380a88153⟩, ⟨0x2000f907583801820a904801f40a0019,46,0x240025031001ac0c4801e003e046c08b8124024604940910187017e003801f00a402a40540087816e0024002400e0001005e05340a7010e02a2054c0aa8011000004340ab80d3015c0618059015a02be042c0598110⟩, ⟨0x10007c83ac1c00c105482400a0019,45,0xd201fe033c07c80d50204041408200b7017002e40c50136026a051809f813e027a02b406f80ae030c041c084810c0162056008800b2021602cc06b015202a0043c06180bf021a055c0ad015f01a602d0070816e⟩, ⟨0x7c83ac1c00c105482400a0019,59,0x1d40388078004200dc03f80080046003000f011b0256045c0920123024a010c0240170015c02e407900f5017c062c0048012022204300588158022002c808580b3001c00f800e0001005e05340a7010e02a2054c0aa8011000004340698090030402900ab815a02be05480a8010f⟩, ⟨0x1baa07582000fa078038814009a0480180080022008,23,0x180033000300d001a400a81290250047808c0116022a007c0ac80b2021602cc0070000021a055c0698091⟩, ⟨0x6c881d60d806482e014009904402000e206c02f81700a004d02200c001e00c,16,0x25204800350034007600e804980c0014605400878155017e0434069803d⟩, ⟨0xb083ac10007d03881700a004d02200c0018005,12,0xf0024800c00350256047c0930123024a04440860091⟩, ⟨0x10007583a01c00d8064830417009904401f40f00710280134060011,29,0x17c006a048408f0116022a003c0c7005e031e002c0c68091014a0038000010d01a600f804480900148055c0ad015f02a4054008780d8⟩, ⟨0x2000fd07c83a01b00b805a8280132087,3,0x32007380d7⟩]
def os : List (Nat × Nat) := [(356,0x337011804c01e40b0049010003c010005), (357,0x375421108003c41d60b003c81a00b00500260124018008), (358,0x6ea842210007883ac1820a904c81e40b00500260124018008), (359,0x36a016107581fc0fa07903401840a0049017003c010005), (360,0x7883ac1c00c105481f40f20500260124022008), (361,0x1b2208c03ac13007903401600a004f0248080022008), (362,0x3c41d60e006082a40f20500260124022008), (363,0x1a9c0b084001e20eb064030415208703c81600a004d0100044010005), (364,0x3ac0f205802801240880350100064018005), (365,0x4001d60e00640304152090), (366,0x1d60e00640304152090), (367,0x6c882c00eb07002000fa05b0280050022008), (368,0x36440eb07001f40e205b0280050022008), (369,0x8003e41d60e006082a412007d0388140032008), (370,0x8003e41d60e006082a412007d0280130032008), (371,0x6c8b58e1f80e404001fa0f906683241700a904381840b2019), (372,0x6c8839c160075838019a0c904001600a0020), (373,0xdeb0ab05201f808003f41f20eb07403241820b804c024010207103081600a004c), (374,0x8003e41d60e006082a41300900388140098008), (375,0x4001f20eb07003041520980480140098008), (376,0x2220eb07001ec0c205c02d014008201b), (377,0x9942220fc07582000fa074030817c0b404400a0044010005), (378,0x364411107e03ac1c008003e81d00b40500220050022008), (379,0x36440eb06f036019e0cd06482e0140099), (380,0x2c015808003ac1d00e006c03341920c105c026411007d03c01c40a0020), (381,0x2000f907583801820a90480140098008), (382,0xd910ab01d60e004001f40e20500260064022008), (383,0xf907583801820a90480140098008), (384,0x6b2022010007c83ac1920c1054826412409004381c40a004c018008002200c), (385,0x10007c83ac1c00c105482400a004c), (386,0x7c83ac1c00c105482400a004c), (387,0xdeb04402000f907583a01820a904401f00e20610280134032011), (388,0x5802000eb070032418208002e0140040019), (389,0x37ac11808003e41d60e805c02040f80710308080032008), (390,0x2000f907583801820a904801c40a0019), (391,0x5802000f907583801820a904801f40a0019), (392,0x82440a0eb03e81840b6041018805002200c), (393,0x1ac808c04001f20f107583241820a9043810004001900a004401e008), (394,0x2000f907583801820a904801f40a0019), (395,0x10007c83ac1c00c105482400a0019), (396,0x7c83ac1c00c105482400a0019), (397,0x1baa07582000fa078038814009a0480180080022008), (398,0x6c881d60d806482e014009904402000e206c02f81700a004d02200c001e00c), (399,0xb083ac10007d03881700a004d02200c0018005), (400,0x10007583a01c00d8064830417009904401f40f00710280134060011), (401,0x2000fd07c83a01b00b805a8280132087)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 356 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1a60d2863c31d18e0c5c61e3061800bdc5642ac14b0a3c50e28213f09ac4c025912a085042420f10707e03d61ea0ed07583a01ce0e286e82cc15f0ae850427e12b08e83e01a80d306903401900b9050826c12a09004381f00f6064031017c08204001e00b4052028 else (if page<2 then 0x473a37d1aa8d246722f117488743d21d10ce84f426a1250807ef3f39e9cf0a7443929c74e3071635099f4ce264031a187cc325f72ae1554aa054d2a59510a8454028b93ac9d44e7270937096c4ae256128493e47e23c11c48b645622290ac8343e01b58d5c6aa353 else 0x678338598acbf658326d930c9664832398f8c5561cb0c185ec2d616308181ebf25eaae8573eb835c02ddd6ecb6f590abe95dcae85722b855b0aac5522a7550ca74529a931496a4751f28bd432a1350027f13e29eb4f4a76532a98e4c6261d2e09584aba3c51e08ee)) else (if page<4 then 0x8b545a22c315f8aec55a27112f897448e245121890447e1f70fa876c34e19f0ce864c30a1790b985bc2960fd07d839416e0750328113ebdf56fa47d0bdb5eb2f54785bbc1dc0e4170d3721b86db36cab639b08d786bbb5b1abed586aa34eda66d30691347da26d06 else (if page<5 then 0x9fecff27f73cd9e54f2278f3c59ddceea75b3ab9bf4daa6d13679b34d966c933f99cccc6637307981cc0a60330097fcbfa5e92e2970cb7e5a727993c49de4dd26d93649ae4d5269931c96a4ad23991b48d246523191848be45d22090c47fe3cd1c78dbc64a317181 else 0xabd55ceae5565aabd4fa97b4bca5c51e28e7472a3851b68d7469a33d19a8cb463a2fd15e8ab43da16508683b41ba0d5066831410a07501a7ff3fe))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5241 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 27, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5241 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 347) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg347 : ∀ k : Fin 3, 5282 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 5325 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (347+k.val)-5282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 350) : 5282 ≤ seedRef (i) ∧ seedRef (i) < 5325 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5282) := by
  have h := origin2Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5282 ≤ i) (hi : i < 5325) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5282+(i-5282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-5282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg350 : ∀ k : Fin 1, 5415 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 5455 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (350+k.val)-5415) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 351) : 5415 ≤ seedRef (i) ∧ seedRef (i) < 5455 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-5415) := by
  have h := origin5Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5415 ≤ i) (hi : i < 5455) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-5415) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 5415+(i-5415)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt5 (i-5415) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg351 : ∀ k : Fin 5, 5455 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 5499 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (351+k.val)-5455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 356) : 5455 ≤ seedRef (i) ∧ seedRef (i) < 5499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5455) := by
  have h := origin6Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5455 ≤ i) (hi : i < 5499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-5455) := by
  simpa only [show 5455+(i-5455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-5455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5499, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs350 : i < 350
  · by_cases hs347 : i < 347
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
  · by_cases hs351 : i < 351
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<46) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<46) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State7]
  by_cases h : i<5499
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5499 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5499) hj
    change Sat f (wantedMask (i-5499))
    rw [q]
    exact outGood f good _ hj
