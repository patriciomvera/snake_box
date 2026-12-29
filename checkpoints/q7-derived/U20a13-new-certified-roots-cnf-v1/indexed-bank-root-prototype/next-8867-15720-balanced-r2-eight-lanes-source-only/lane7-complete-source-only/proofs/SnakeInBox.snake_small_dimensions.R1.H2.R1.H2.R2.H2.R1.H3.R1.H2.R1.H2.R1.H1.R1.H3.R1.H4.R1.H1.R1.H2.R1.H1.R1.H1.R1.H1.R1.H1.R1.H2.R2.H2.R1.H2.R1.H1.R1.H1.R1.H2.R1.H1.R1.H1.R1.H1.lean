import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x6520114004, 0xe005, 0x82408802400a0030010005, 0x21103281600a004900a0030010005, 0xd916b1c41a06d03281680a00490220030010005, 0xb083ac1cc0e403401680b00500248048010005, 0x34012005, 0xc8044012005, 0x54012005, 0x248064012005, 0x2480a4012005, 0x114012005, 0x1ac807803ac1c80e006d83381900c105c02a41400910438130012005, 0x4401a005, 0x11401a005, 0x13401a005, 0x26005, 0x6402a005, 0x11402a005, 0x5300fa071028013402a005, 0x9382300580148080032005, 0x3539a6d0a403200f20580280134052005, 0x26812408a005, 0x32812408a005, 0x3591a6d066032008a005, 0x53019807d0388134092005, 0x6c8b58e14c06601b00b8056028013c09a005, 0xa603300e206502e014009a005, 0x32ec0900090040014006, 0x21c02e00f004001e006, 0x8440ce050027812408803101700b0020008, 0x8c01840ae02000f8064028008, 0x5200d00610248118088008, 0x5200ce0580280124088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0xa401e40ce058028013c092008, 0x40a06a01d00b805800a, 0x42206a01d00b805800a, 0x14a02d013009600a, 0x14a02d013809600a, 0x1d600b, 0x8240b803c010006802800c, 0x1bd6dd488240b803b010007c02800c, 0x10481840b603c01d808002800c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x3600d, 0x8f02780bc03e01d808003e00e, 0x5380dc05e027813408c00e, 0x5380dc05e028013c08c00e, 0x1f807c03600f, 0x2780bc03e00f, 0xc405e00f, 0x11e00f, 0xcdc06401820a9046021c03c010, 0x184042011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x122011, 0x8240e805c02c0154088014, 0xd9103f41f20eb06482440f8015, 0x66e03300d805c028010e015, 0x66e0130018, 0x308164092019, 0x8240f405e02e016c09401a, 0x1ec07601b, 0x16c09601b, 0x13601b, 0x19b806c0304152099048823010e01e, 0x66e013c01e, 0x3f80fc07601f, 0x30817c09e01f, 0x30817c0b601f, 0x19b808f024411e08702f016c07c020, 0x3645ac70b0038010007102e0168092020, 0xb0038010007f030813c09a020, 0x6ea7645ac70a683f81c0080030813c09a020, 0xb0038010006102e01600a0020, 0xb003800fa07903081600a0020, 0x1b22d6385801c008002f01700a0020, 0x14a025, 0x10007883ac1d00c1054826410e028, 0xab03820fd07c83ac1d00c105802a410e028, 0x4ca22507403401920c405802a410e028, 0xd403a01700b00548290110028, 0xd403a01700b00548298110028, 0xb802000e206e0340134082029, 0x348194092029, 0x34819c092029, 0x3881a40ce029, 0x1b5007581c40d2029, 0x38810406202d, 0x1b406202d, 0x3881b409a02d, 0x38810406202f, 0x7602f, 0x36a017007581f40e2068028013c082030, 0x2e014e04001c40ce05e028013c094030, 0x36a017007582000fa071034014009e030, 0x5c0100071036019c0a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00a0030, 0x608104072031, 0x40a0eb0388104074031, 0x60810407a031, 0x60810407e031, 0x3881b40d2031, 0x34dc0ba05a02b8158034, 0x4ca034, 0x5e00fa0790340160082035, 0xbe03f010007d03881940b8035, 0x110837016a0a50500268118035, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x2f40fa03e01ec0b403a, 0x3e81ec0b603b, 0x1a6e13802e815c0ac03f81f407e03d, 0x1f408203d, 0x15509380fa03d, 0xbf03f80fe07a038818409e03e, 0xbf02000fe07a03b01b80bc03e, 0xbf03f810007f03b01b80bc03e, 0xbf03f810007f03d01b80bc03e, 0x17e03f, 0x2aa0800304152099048823010e040, 0x10007583601820b0054826410e040, 0x1560aa838010006082a4122040, 0x3e41e20eb06082a4140040, 0x15507002000c105c02c0140040, 0x4e2040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x9c0182041, 0x5200d0058028012408c044, 0xa401e40e2068030812408c044, 0xa401e40ce058028013c092044, 0x18a045, 0x5380dc05e028013c094046, 0x33813c092047, 0x37813c096047, 0x33815c09e047, 0x1dc0ae047, 0x1a40ce047, 0x1bc0ce047, 0x1dc0ce047, 0x6df35380eb06c034019e0b0054821c0e0048, 0xd4e69b4190048, 0x3645ac703081680b2049, 0x3c81840b2049, 0x192049, 0x2d813c09a04b, 0x1ec0b604b, 0xd646a6c3980eb06e031011804c, 0xe603b01b80d0066832811804c, 0x3b01b80d006683281820a9050024812204c, 0x3980eb068033414204c, 0x7301d80d0066832818804c, 0x6b203fa0f007583901c00db067032819004c, 0xd646a6c19804c, 0xb801fc0fa07103701a00a004d, 0x1840ba04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0x15507002000cd06082a412204d, 0x6e833418a04d, 0x93c19a04d, 0x99019a04d, 0x9c419a04d, 0x6c881d60c9058028012204e, 0xd646a6c19c04e, 0x30817c0ae04f, 0x30817c0b604f, 0x33700eb06082e01600a0030817c0ba04f, 0x3f81840be04f, 0x3591a9bcdc03601700b0050026412208804381840be04f, 0x3881bc0ce04f, 0x3f81c40de04f, 0x5801c008003081780b0050, 0x5c010007103701b00d0050, 0x1a2051, 0x1b22d6381680ac054, 0x3f81dc0ce057, 0x5e010007903b01d00d0058, 0x1b2059, 0xd916bd41b405a, 0x1840ba05b, 0x3f81840be05b, 0x1b605b, 0x1f40c205d, 0x1ba05d, 0xd646a6f370091047821c0c205f, 0x1be05f, 0xd916b1c1c0060, 0x4081e40e2061, 0x4081f40e2061, 0x2aa0e003e41820b005002040e2061, 0x21403901a80cc064, 0x36a1b2107303900cc064, 0x3e81c40da065, 0x1d40da065, 0x1dc0d2067, 0x3f81c40de067, 0x1d2069, 0x1d606b, 0xdd507c02000eb05802a40f0070, 0xdbe6d3c1e0070, 0x1e2071, 0x3755b7b07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1ea075, 0x1f2079, 0x7f02000fd07c83ac16a07c, 0x37ac1fc08003ac1b807c, 0xdeb6ea41f807c, 0x55a07c, 0xff04001fe0fa077037817c07e, 0xdeb6ea41fc07e, 0x202081, 0x6520114086, 0x1560aa84400d805c02c01520a004c8244110087, 0x3fe0eb06f03681b00b80500264110087, 0x548244112087, 0x6482a4112087, 0x6401820a904f8244118087, 0x7381d60d0067832411c087, 0x67824411e087, 0x29c11e087, 0x31c11e087, 0xf883ac1a00cf0580280122087, 0x7381dc0d0067832812e087, 0x2000f107583a01b00c105c02a4132087, 0x7381d60d0067832413e087, 0x7201f20d70680324152087, 0x67832418e087, 0xc803041520a00488238118088, 0x6401600a00488238118088, 0x7883ac1920b0054824411c088, 0x64019a0c90580280122088, 0xcc03041520a004c8258128088, 0x6601b00b80500264128088, 0xd403a01700b00548298148088, 0x1c80e203a01c80d0066032418c088, 0x1d608b, 0x8c41a00b0050024812208c, 0x8b41b80bc050026812808c, 0x33412208d, 0x12a08d, 0x1ba08d, 0x8003c41d60cd0580280124091, 0x3590100075834019a0c806082a4124091, 0x304142091, 0x6082c4152091, 0x688334192091, 0x788344192091, 0x68833c19a091, 0x78834419e091, 0x45a0da05d0278136092, 0x21d07703781a00cf06302e8158092, 0x4600f206d03581a8092, 0x6c8b58e093, 0x35418a095, 0x1ba095, 0x7601f00e006c83581a8098, 0x6082e4152099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x49e09e, 0x7f830417e09f, 0xe004001820be05e02e01600a0, 0x1a407202d01580a5, 0x7883041620a9, 0x7c83041720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x7c02000f107703b01a00b0, 0x4ca0b4, 0x1d60bb, 0x3f41820bd, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x1c407203501900c5, 0x3641aa0c5, 0x1d60cb, 0x3741aa0cd, 0x3741b60cd, 0x3f41ba0cd, 0x1b22d6383681ac0d4, 0xd7a6b1c1ac0d4, 0x37c1b20d7, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x5560fa, 0x40a10f, 0x410119, 0x41a119, 0x40a11f, 0x41a149, 0x422149, 0x40a14b, 0x42214d, 0x40a14f, 0x408161, 0x410161, 0x418161, 0x420161, 0x42a161, 0x422171, 0x41a179, 0x40a17b, 0x41217d, 0x40a17f, 0x440191, 0x448191, 0x452191, 0x45a191, 0x462191, 0x44a199, 0x450199, 0x4421a5, 0x44a1a9, 0x4401c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x44a1c9, 0x4601c9, 0x4421cd, 0x4521cd, 0x43a1cf, 0x44a1d9, 0x4381f1, 0x4401f1, 0x4481f1, 0x4581f1, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0xa603300b6050027813408800c, 0xeb06783341900a0048822010e04c, 0x3220f407583041700b504c822010e034, 0x7e83ac1b00cd0640304152099048821c0f804c, 0x15505f019a08003e81e40e204d, 0xdeb83ac1c00c1, 0x1b5007581c40d2049, 0x1b2207c83ac1c00d904c82000d005c0280124040008, 0x3ac0f205802801240880350100064018005, 0x1d60e00640304152090, 0x5802000eb070032418208002e0140040019, 0x1d60e006082a4120050]
def ts : List Step := [⟨0xeb0700304152090,85,0x20270014800a00f500ae045400380110216010007980fb0138049c094811001ce0490045812b01d403b0072809e013e05740a9014f020c05700ad00ba02c005780af809401dc046c08a0116014202b00680039007400ec05b017f01c602600be8038001a007008c811e025c04bc09281350052035009800d50210030c0b6016a0268037c0008010000004c807b816802d204cc0b5816d02de05c00b98179⟩, ⟨0x16008003ac1c00c105c02a410007102e0140092020,40,0x1b8044406e804701c2010005e804a017c030802080ba00980144027812f0262034c06a8171026a04c0061816c02d404d00b4813302d605b40b780e201be04c80b8017302f203dc07f8180⟩, ⟨0xb004001d60e006403041700a904001c40a0020,29,0xaf016802b004b0175014202f00518181018605b00b50169026605ac07100df026403dc07f8100030002540b6816f02e005cc0bc8134⟩, ⟨0x37ac10007c83ac1820b005002040e2061,18,0x6c011d02c4059c0a980da01b6020c06300c5010804d809880d301aa05c409a8130⟩, ⟨0x36a1ac80a403ac1900a0048822010e0680308140032005,19,0x23405600c802ea005c00b0018004600880048041025804b40b7016c02d402540b68134⟩, ⟨0x3645a9bcdc082423c0b80580280132091046022010e06102c813c09203e01e00ec04000c,11,0x5300a800f0007e012c01600b1012c02e80b6016f⟩, ⟨0x2c20f907803ac1c00c806082a40d005c02c014009803c01d808002800c,51,0x41c006010f021c05380028046006e00b0015812c025a034c0b881350210004001e0115012a050402001840278050c000017201a804c006a80c302d805a4099816b02da05d407100ff01be04c807b80fa014205bc0b8017302f205a809a0180⟩, ⟨0x16107c83c01d60e0064030415206802e014009803e01e00ec04000c,42,0x110008002406180c28100022a02540a0813a028001000c2013c028600000b900d402600354061816c02d204cc0b5816d01f402b00ba80a101c403fc0c000df026403dc0b5013402de05c00b98179⟩, ⟨0x8003e41d60e0064030415207d0388140098020,70,0x470042016a01d40648096018e02c40100022003c05ec0070006005e061c02e806000d201ac03b806400fc02b007d01750142033809b0131007803440a001410288051402001840278050c0c10183020004540bd009501fe03880c000df000004c807b817201a804c006a8169026605ac0b6816f017e030c0b8017302f205b00b50134⟩, ⟨0x4001f20eb07003201820a903e81c40a0020,42,0x3f008701f402a800c8188026c04c409f0040030804f00a181820306040008a817a012a03fc071018001be000009900f702e4035009800d5018605b00b5013402d204cc0b5816d02de05c00b98179⟩, ⟨0x3e41e00eb07003201820a904c82000f806802e0140098020,32,0x2520030087810e02f605dc0ba80a1025805b00b5000001c4037c09900f701fe060008a809502da05bc0b80173026803680bc80d301aa05c409a8130⟩, ⟨0x1bd608003ac1820a904c82440f8040,14,0x6c816201f8054c03f0080026c04c406f813202e005cc07b80db⟩, ⟨0x6f582000eb05c02c01520a004c82440f806102c8134096049,27,0x53c0a580f401e003f008500e601b202b00b1009901c0025805d0136026205b00b5013402de038806f813202e005cc07b80db⟩, ⟨0x4001f20eb07003201820a903881700a0020,64,0x5401a80220066005002480468008011000880c600c8005a006c0550016001e0628096012d005205b80688141027a05000a2813e010e062c0c48040030804f00a181820306040008a817a012a03fc07100df000004c807b817201a804c006a80c302d805a809a0169026605ac0b6816f02e005cc0c00179⟩, ⟨0x2000f907583801900c105481c40a0020,54,0x9500bb021e0438050017702ea028406c80bc014603000c680da031201000c2013c028606080c1817a01a204b009280d302e204d4061816c02d405c806a013001aa00000b4813302d6038806f813201ee03fc0800180022a02540b6816f02e005cc0bc8134⟩, ⟨0x6ea81d60e004001700a0049022008003200c,24,0x1900084001813c0286013c0048041002204b0096816e018605b00b5013402e4035009800d5000004c80b800f7⟩, ⟨0x8003e41e20eb07003041520800280124088020,42,0x64005a00b205ec00500eb00a601000c7812c025a05b80b900d40260035406f8169026605ac0b681150230003c000013201ee028c05080fd020003fc0c0010802de030c0b8017302f205b00b50134⟩, ⟨0x10007c83ac1c00c806082a40a0020,53,0xe701ea03bc08980fc01b0036406d0086032005340a9015102c400600b0816002be03f40408118019e03400c701190258034c0b8813501a804c006a8108018605b00b5000001c4037c09900f701fe04000c000d7022a02540b6816f02e005cc0bc8134⟩, ⟨0x1baa07583801900a0048822010006802e0140040019,21,0x1420276013c0c20041018605b00b5017201a804c006a800001be04c807b809502da05bc0b80134⟩, ⟨0x6c8b58e16007002000fe07102e0140092020,4,0x17a013002880c3⟩, ⟨0x36a1ac810885f829c14a08703f81d60c8050024411008704001fc0fa0710308140098006,33,0x7c009002680130027003a00d40460032011a032002f00c9016a02c00598064015805d4050812c025a0338014816e02d805a801e017a012a05b409a0145⟩, ⟨0x7c83ac1c00c806082a40a0020,56,0xe001b806380a9019800640510194029004f80a28137027a052409f81440282050c0a0019302f402fc06800dd01b40480091012101bc064404a80ce01a605c409a80c302d805a809a017201a804c006a816d02de000400000e201be04c80b8017302f203dc07f8180⟩, ⟨0x5802000f907583801820a904001700a0020,28,0x16202e80200051009e05f8061816c02d404d00b4813302d605b40b780e201be04c807b8115015606540b8017302f203fc0800180⟩, ⟨0x35900f907583241820a9049024410e04c,17,0xed020e0564093012701f0027408080fa014204c0097012502d404d007f8100⟩, ⟨0x2aa08003341920c1054824411004d,6,0xaa014d014c03c807f8100⟩, ⟨0x6f584122050b8053023010007c83ac1980c906082c015208003e81c40c20500278134040010,49,0x7f021a01a4020002b003e007401a803100ca023c056800b003400b800980a501a605c409a80df000205a4099816b02da05bc007813f026e02c8064001b01460000099017001ee05c806a0173026003540b7016c02d404d0096012d⟩, ⟨0x2000fd07c83ac1820b805802800f8040,10,0x6c0162023a054c0b38082010604d809880db⟩, ⟨0xdeb0ab04122050b804001fa0f907583a01820b005482800e206e03401840a004f0268104040014,36,0xf203740888043008e0448015002b00a801a8034806b00b0019806980d502e204d409800df02d204cc0b5816d02de04540078000026405c00b980f70146060c0a4811f⟩, ⟨0x1bd610488142980eb06601c40d2061028013c09a0410188080028010,35,0xc4056801d003400ac036006000d2034c0b881350002003c09f813701640244064001b01460000099017001ee05c806a0173026003540b7016c02d404d0096012d⟩, ⟨0x5c029c080038819c0c205b028013c09a030,3,0x18c0570099⟩, ⟨0xdeb6ea441210e02e00ec040014008003c018006,3,0x740158061⟩, ⟨0xdeb082440a0eb06082fc10007c03b01b80bc05c02d013c09a0460160080028010,34,0x88804701ba00d003d002500e806780188131019c00a406980d502e204d4098000102d204cc0b5816d02de003c000013202e005cc07b813f029204dc0a3807d⟩, ⟨0x10007c83ac1c00c105481c40a0020,76,0x222037402380b00092067c0ce805f00ca067008900540122032c02d819b0334047c01f00da01b6066405900c80036066009c813e028a04fc0a10141028605000cb0183025804b409b013101a605c409a816e02e4035009800d5000005a4099816b02da00f00710115015603fc08001170146065c0ca818001be04c807b810802de030c0b8017302f205b00b50134⟩, ⟨0x55420907403341920b805802a414009104381f40b804d014008002800c,18,0x3880a700ac011402a81520054052c0a50078023a01b8079010101f402a005480e2⟩, ⟨0x7c83ac1c00c105481c40a0020,79,0xcc015001d00ec00d403d8031010602e004780c80338006800d81a100b8019c0510145026e052409f81410286050002680b00166004c052804e01ba0368091012101bc068008c811a023c04b009681360262034c0b8813502dc05c806a013001aa05ac0b680010078045405580ff0200045c00780000146065c0ca818001be04c807b810802de030c0b8017302f205b00b50134⟩, ⟨0x3e41d60e006082a40a0020,36,0x1ec05600ab00e802c0057c07880fd0240046c08100d00344045c0ca812c025c04bc09a80d402600354084016c02d404d007100df026405c00b9817901ee03fc0800180⟩, ⟨0x1b50d6408142f81780b804001d60cd0640304152099048821c0fa07903881840a0020,40,0x60030401b00e4006e03bc0bb00d600e401b4034006900d601bc03100ac00fc05d407d01780232046808f0136026205a80b4813302d600f007100ff012e05e804a816d0268031009d010c⟩, ⟨0x2000eb07003201820a903e81c40a0020,46,0xc80a1034805180a4013e028a01000a10141028605000c90050017e00000b4813302d6038806f813201ee03fc0c0009702f402540b6816f02e4035006200c302e005b00b5013401a4068c098017302f203540b88135⟩, ⟨0x10007803ac1c00cd064030415207c,46,0x7c8109020a048c050009b014c03900aa815b0298055c0b3016502c8058c06c8103025003f807d011e0258049409b013102de04200b6016a0268037c099017002e603dc07f8180023e03680bc80d301aa05c409a8130⟩, ⟨0x10007583801900c105481c40a0020,58,0x34007300cc024c04900c80112006c0c58146027804f80a280400284050c0c9004f0146006005081a6034a03100bd00d1025804b40b7017201a800000b4813302d6038806f813201ee03fc0c00097012a05b40b780c302e005b00b5013401a4068c098017302f203540b88135⟩, ⟨0x8003c41d60cf0580280122087,5,0x11c01d20410097012f⟩, ⟨0xeb07003300fa079030814009e04d024811004000c,13,0xc701480228017013c027c05100a18050019c035404b80a3⟩, ⟨0x10007583801900c105482000a0020,64,0x16e024005c803d001002200650004019a031c029808a002a05d00170146027804f80200144028405040a1818f009e03380b4813302d6025c04a816d01a4068c0b88018001e000005180a101fa0420061816c015806a006801a701a804c006a8135020003fc0c000df026403dc0b5013402de05c00b98179⟩, ⟨0x8003ac1c00c806082a40a0020,49,0x17c00dc01000b3818b010602140d500db035202b00d4000f0030028407e80d0034e04d809880d40210000006f813201ee05a4099816b01fe04000c00097012a05b40b780c302e005b00b5013401a4068c098017302f203540b88135⟩, ⟨0xa401e40ce058028013c092005,3,0x2c012008a⟩]
def os : List (Nat × Nat) := [(384,0xeb0700304152090), (385,0x16008003ac1c00c105c02a410007102e0140092020), (386,0xb004001d60e006403041700a904001c40a0020), (387,0x37ac10007c83ac1820b005002040e2061), (388,0x36a1ac80a403ac1900a0048822010e0680308140032005), (389,0x3645a9bcdc082423c0b80580280132091046022010e06102c813c09203e01e00ec04000c), (390,0x2c20f907803ac1c00c806082a40d005c02c014009803c01d808002800c), (391,0x16107c83c01d60e0064030415206802e014009803e01e00ec04000c), (392,0x8003e41d60e0064030415207d0388140098020), (393,0x4001f20eb07003201820a903e81c40a0020), (394,0x3e41e00eb07003201820a904c82000f806802e0140098020), (395,0x1bd608003ac1820a904c82440f8040), (396,0x6f582000eb05c02c01520a004c82440f806102c8134096049), (397,0x4001f20eb07003201820a903881700a0020), (398,0x2000f907583801900c105481c40a0020), (399,0x6ea81d60e004001700a0049022008003200c), (400,0x8003e41e20eb07003041520800280124088020), (401,0x10007c83ac1c00c806082a40a0020), (402,0x1baa07583801900a0048822010006802e0140040019), (403,0x6c8b58e16007002000fe07102e0140092020), (404,0x36a1ac810885f829c14a08703f81d60c8050024411008704001fc0fa0710308140098006), (405,0x7c83ac1c00c806082a40a0020), (406,0x5802000f907583801820a904001700a0020), (407,0x35900f907583241820a9049024410e04c), (408,0x2aa08003341920c1054824411004d), (409,0x6f584122050b8053023010007c83ac1980c906082c015208003e81c40c20500278134040010), (410,0x2000fd07c83ac1820b805802800f8040), (411,0xdeb0ab04122050b804001fa0f907583a01820b005482800e206e03401840a004f0268104040014), (412,0x1bd610488142980eb06601c40d2061028013c09a0410188080028010), (413,0x5c029c080038819c0c205b028013c09a030), (414,0xdeb6ea441210e02e00ec040014008003c018006), (415,0xdeb082440a0eb06082fc10007c03b01b80bc05c02d013c09a0460160080028010), (416,0x10007c83ac1c00c105481c40a0020), (417,0x55420907403341920b805802a414009104381f40b804d014008002800c), (418,0x7c83ac1c00c105481c40a0020), (419,0x3e41d60e006082a40a0020), (420,0x1b50d6408142f81780b804001d60cd0640304152099048821c0fa07903881840a0020), (421,0x2000eb07003201820a903e81c40a0020), (422,0x10007803ac1c00cd064030415207c), (423,0x10007583801900c105481c40a0020), (424,0x8003c41d60cf0580280122087), (425,0xeb07003300fa079030814009e04d024811004000c), (426,0x10007583801900c105482000a0020), (427,0x8003ac1c00c806082a40a0020), (428,0xa401e40ce058028013c092005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 384 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1e28f1074c36c1b30d906c234a1930c7861e3091828bc85e22e11620ac855a2961478a1c4fc27113809ac4d0214109083c41c20c0f1074c2c615f0a8053c2921460a084fc23a0dc06a034c1a00c804f8278136089043821810608103d81e80be05602180c0052028 else (if page<2 then 0x45ea2ed150894449224111688743d21e50a8848411a088f807b43d49e14ef473c3991cbce5272538e9c64e2c70c3831c04dc66de3621ae8d7267d33b99bccdc66831a18b0c4261f30c96e8aaa5502a694e8a72537295939c9c24d1256124c90447d23c119c89e42b else 0x57d2bbd5c8ae156f2b61572ab55432a094aaa53528a93d49aa4c525a92548ea3e51ea8cd462a2f513a88d432a18509a8153f89f44f8a7ad3bc9db4eca6953389954c3a60d2e09694ac255d2ac9554a8a5392909424a0a48524091f48f23c51e08ee473a35519c8c8)) else (if page<4 then 0x7593a79d3ae50720b901c52e2070d3729b84db36d836b5b4cd9d6ce3651b1cd806bbb5a5a9cd3e69e34dda64d2a6913471a1ed0a678338598acbf64db26191cc7c62ab119872c30617b0b5854c20607afc97aabc35e0aed976aba15cfade96ecb755b7ac8562ab0c else (if page<5 then 0x972cb865af2d396949f64f1277931c95a47323691a48ca463230917c8ba4412188e5c6ea36f1928c8463e30313d896448e24511f87d43b614b07d83d41ca0b704081d40e60650227f3bef1f5efa17b9bdc5edaf597a83c6de30ef07713b61daaecb763bb15d84eb8 else 0xae7d66eb0b583ab1d57eaaf510a72d37698d497a3c51ce8e5470a35d1a68cf466a32d18e8af455a1ed07683941ba0d50667fd3fc9fdcfea7b13ca9e3cf1677b3ba9d74eb67573aa9d3cdfa6e33679b34d766b935b9ad4d6667f339998ccb2635302980cc025ff2fe))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 52, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5241 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 372) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.u13Bank14317) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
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
theorem origin1Pg372 : ∀ k : Fin 1, 5241 ≤ seedRef (372+k.val) ∧ seedRef (372+k.val) < 5282 ∧ seedMask (372+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (372+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 372 ≤ i) (hi : i < 373) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5241) := by
  have h := origin1Pg372 ⟨i-372,by omega⟩
  rw [show 372+(i-372)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-5241) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg373 : ∀ k : Fin 1, 5282 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 5325 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (373+k.val)-5282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 374) : 5282 ≤ seedRef (i) ∧ seedRef (i) < 5325 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5282) := by
  have h := origin2Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5282 ≤ i) (hi : i < 5325) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-5282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5282+(i-5282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-5282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg374 : ∀ k : Fin 2, 5325 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 5370 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (374+k.val)-5325) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 376) : 5325 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5325) := by
  have h := origin3Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5325 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-5325) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 5325+(i-5325)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-5325) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg376 : ∀ k : Fin 1, 5370 ≤ seedRef (376+k.val) ∧ seedRef (376+k.val) < 5415 ∧ seedMask (376+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (376+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 376 ≤ i) (hi : i < 377) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5415 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg376 ⟨i-376,by omega⟩
  rw [show 376+(i-376)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5415) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-5370) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg377 : ∀ k : Fin 3, 5455 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 5499 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (377+k.val)-5455) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 380) : 5455 ≤ seedRef (i) ∧ seedRef (i) < 5499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5455) := by
  have h := origin6Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5455 ≤ i) (hi : i < 5499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-5455) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5455+(i-5455)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-5455) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg380 : ∀ k : Fin 3, 5499 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 5545 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (380+k.val)-5499) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 383) : 5499 ≤ seedRef (i) ∧ seedRef (i) < 5545 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5499) := by
  have h := origin7Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5499 ≤ i) (hi : i < 5545) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-5499) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5499+(i-5499)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-5499) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg383 : ∀ k : Fin 1, 5545 ≤ seedRef (383+k.val) ∧ seedRef (383+k.val) < 5584 ∧ seedMask (383+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (383+k.val)-5545) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 383 ≤ i) (hi : i < 384) : 5545 ≤ seedRef (i) ∧ seedRef (i) < 5584 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5545) := by
  have h := origin8Pg383 ⟨i-383,by omega⟩
  rw [show 383+(i-383)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5545 ≤ i) (hi : i < 5584) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-5545) := by
  simpa only [show 5545+(i-5545)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-5545) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5584, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs376 : i < 376
  · by_cases hs373 : i < 373
    · by_cases hs372 : i < 372
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs374 : i < 374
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
  · by_cases hs380 : i < 380
    · by_cases hs377 : i < 377
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs383 : i < 383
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
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh9]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State9]
  by_cases h : i<5584
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5584 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5584) hj
    change Sat f (wantedMask (i-5584))
    rw [q]
    exact outGood f good _ hj
