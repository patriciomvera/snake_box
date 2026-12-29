import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x83408802400a0030010005, 0x1bd703281600a004900a0030010005, 0x1a9c08883e41d60e106c81c40a004f00a0030010005, 0x4441f00f007581600a004f0248030010005, 0x44009e0300100044010005, 0x1b2307581a00b00500278124010005, 0x6d4b5920e607201a00b40580280124010005, 0x248064012005, 0x2480a4012005, 0x8801400920410180044014005, 0x337011004c02401140500180044018005, 0x3ac0b005002481100700350100064018005, 0x82409204401a80a4018005, 0x4401a005, 0x13401a005, 0x4400a004f024807c022005, 0x2200eb06703201300710180080022005, 0x26005, 0x6402a005, 0xd402a005, 0x4600b004902080d4032005, 0x34dc2ac09403ac1620910340100032005, 0xcf309382300a804c0160040005, 0x3280a404a005, 0x3280d404a005, 0xa8034013409203801a80c0052005, 0x36a5b230b804a01e00eb05402000ce05001c00c0052005, 0x37ae04d02480d4052005, 0xa401a00b00500268124052005, 0xd9183ac0e20580278124052005, 0x1bd703881700a004d01e00c005a005, 0x36460eb06601f40e20500268104060005, 0xcc04001f40e20680268124060005, 0x6c8c1d60cc03e81c40c205c0280134060005, 0x6c8c1d60cc04001c40d805c0280134060005, 0x1b52d91e9b826810007e83e41e00eb06e03601900bc05c02a0082005, 0x26812408a005, 0x6b234da0e1068824408a005, 0xa603300e206502e014009a005, 0x1b23d3783ac1c20d104881e40e2005, 0xd6569bc1c20d104881f40e2005, 0x10e831814c096047022010e006, 0x4400a00300088038018008, 0xa4019c0a004f0248110052008, 0x5200d00500248118088008, 0x5200d00610248118088008, 0x5200e20670278124088008, 0x1acad4e85201c20d106402440e406a0338124088008, 0xa401e40ce058028013c092008, 0x32ec0920480124024009, 0x32ec0920480228092009, 0x1d600b, 0x6f5c0b803c010006802800c, 0x33010007103701b00b8050026811006000c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x11e00f, 0x19760490240024010, 0xcbb0240114010, 0x40a07202d01580a8012, 0x42015, 0x19b807583841b2091043813003c018, 0xcdd65dc130018, 0x66e0130018, 0x5582aa0a0030010004101e00c0040019, 0x104042019, 0x2080e4052019, 0xa0030010004101e00d4060019, 0x2080e406a019, 0x2c8154092019, 0x2c815c092019, 0x3645ac702d0164092019, 0x308164092019, 0xfc07601b, 0x16c09601b, 0xcf037814009f04d025811c01e, 0x66e013c01e, 0x10404201f, 0x2080fc06e01f, 0x3f810407e01f, 0x14006002000f204101e00d4060020, 0x1d60b1048810407c020, 0x184082021, 0x7082040c2021, 0x19b804c0240114021, 0x8340e806c0340194088024, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x6eac4e010007583841b00c104c824410e0710308134060029, 0x2080e406a029, 0xb802000e206e0340134082029, 0x348194092029, 0x3881a4092029, 0x36a5b2307581c40d2029, 0x69b813c04101f80e806e02c, 0x34dc0eb03f810407e02c, 0x3881b409a02d, 0x3e81b409a02d, 0x1b2307581f40e2068028013c082030, 0xd9183ac0fa079038813c092030, 0x1b2307582000fa079038814009e030, 0x101075838418207c038814009e030, 0x19b8088027812008a04381c409e030, 0x5c00e206e03601a00a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0x7f41d60c105e02d4150099049024410e034, 0x6d01fa0d505c02d4148034, 0xd3703ac168034, 0x4ca034, 0x2f00f807803ac0fa07002c0124082035, 0x7a82f416a035, 0xd3703ac16c036, 0x4ce036, 0x15509c008203d, 0x17e03f, 0xeb070834418009204881f40e2040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x6c882020eb068813c09a041, 0x4081c40c2041, 0x4081f40c2041, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x35921fc07582040e2041, 0x7f01e00eb07082040fe041, 0x1d60c10588244102041, 0x12c07f01fc0f00758384102041, 0x6082e4162041, 0x6082fc162041, 0x5200d0058028012408c044, 0x33813c092047, 0x37813c096047, 0x1640ae047, 0x3591a6d0708344098048, 0xd4e69b4190048, 0xd6569bc190048, 0x3645ac703081680b2049, 0x1ac903081680b2049, 0x3c81840b2049, 0x6b241d60d104881a40c0049, 0x3881a40ce049, 0x21407581c40d2049, 0x1b2307581c40d2049, 0x1b2307581e40d2049, 0x2d813c09a04b, 0x3595a9b067033009c04c, 0x7583841800b1048021c0e004c, 0x1fd07583781b80db06a033419004c, 0xd646a6c19804c, 0xd656a7419804c, 0xeb068817409e04d, 0xd9184041e00eb07082c40a004d, 0x1ac902e81640ac04d, 0x1840ba04d, 0x3e81c40da04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3881bc0ce04f, 0x3f81c40de04f, 0x1a2051, 0xd6481680ac054, 0x7082040c2059, 0x1b2059, 0x1b605b, 0x35920eb06882440e0060, 0xf004001c20de06e0360140060, 0x522060, 0x7083641a2061, 0x7083741a2061, 0x70837c1a2061, 0x8083841a2061, 0xa401c2061, 0x20503901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1a9d0e703ac1c209104381c40de067, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbf6d441e0070, 0xdd587f01d60e106082040f2071, 0x3754100075838419a0c0058824010e071, 0x1e2071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x7e82040fa075, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x6b241f0078, 0xdeb09601d60e106f02f80fc07c, 0x1ba907f03f00fc07c, 0x6eac3f8100075838418207c, 0x6f583f8100075838418207c, 0x9603f810007e83ac1c207c, 0x37561fc08003ac1c207c, 0x37ac1fc08003ac1c207c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x55a07c, 0xdd587f82000f907582f816e07e, 0xff04001fe0fa077037817c07e, 0x7f82000ff07b03ac1bc07e, 0x6eac1fc07e, 0xab0520266132096049c07e, 0x1560aa852027012c06601b00cc0500264110087, 0x126087, 0x4f826412e087, 0x27012706601b00c105a8280132087, 0x6601f20d805a8280132087, 0xeb0708340162087, 0x6601b00b80500264128088, 0x6882c4122089, 0x1d608b, 0x4420df06e02f01740a004f025012408c, 0x6882c412208d, 0x6882c412208f, 0x6c01e00c005882b8158090, 0x3300d805a82a4132091, 0x384142091, 0x6082c4152091, 0x708344192091, 0x70834419a091, 0x70834419e091, 0x7883841a2091, 0x4600f206d03581a8092, 0x8841e80dc06c0354188094, 0x2d4132095, 0x32c0d605b0278130097, 0x7c8304172099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x7c83841b2099, 0x8841f40de06e036c19409a, 0x36c13e09b, 0x49e09e, 0x2900f004001fe0e106e036014009f, 0x3645ac7070837c1a809f, 0x7083641a20a1, 0xd203ac1500a5, 0x7482c41520a7, 0x6c01e00c005882b81580a8, 0x4b20a8, 0x7c82e416a0a9, 0x1d60ad, 0x1d60af, 0x4ca0b4, 0x30417a0b5, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0x1560aa81fa0bd, 0x4e20c0, 0x1c407203301900c5, 0x38c0e606b03381900c7, 0x7083641a20c9, 0x1d60cb, 0x70834419e0cd, 0x7883841a20cd, 0x7883841a20cf, 0x7083741b20d1, 0x70837c1b20d1, 0x8083841b20d1, 0x70837c1ba0d1, 0x1b22d6383681ac0d4, 0x3841ba0d5, 0x7f83841be0d7, 0x3dc1be0d7, 0x7f83e41ee0d7, 0x3841ba0db, 0x7f83841be0db, 0x3f41c20dd, 0xd4e89641d60e1, 0x1d60e5, 0x1d60e7, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x410129, 0x37ae129, 0x37ae135, 0x37ae141, 0x408149, 0x41a149, 0x37ae149, 0x40814d, 0x41814d, 0x42a14d, 0x37ae14d, 0x428171, 0x37ae171, 0x37ae179, 0x43a197, 0x438199, 0x440199, 0x44a199, 0x462199, 0x44019f, 0x44a1a5, 0x4401b1, 0x4521b1, 0x44a1b5, 0x4421c5, 0x43a1c7, 0x43a1cf, 0x4481e1, 0x45a1e1, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x43a1ff, 0x52224f, 0x522259, 0xa444e0264, 0x1560aa84e0264, 0x55a291, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x53019807d0388134092005, 0x1b2307581f40e2068030814009e030, 0x3ac1c20d106601f40e20610268120060005, 0x19b8088026012008a043814006000c, 0x1d60e106c02c4120087, 0x3ac1c20d8058821c0c004c, 0x1babd3707f82000f9075830016209104000d4058020, 0x3645ac70a401e40ce05a028013c092044, 0x3ac1c20d8058821c0e0060]
def ts : List Step := [⟨0x7583841b00c0058821c0c0048,67,0x18403a00f601a2035006280770096020403f8053006c0114021804101ac00540a3813c029c01c40a6814b029204680a90020025c033006780d002c6008404f015f013a057003b01550146046c0ad007a024202340470123024e04800ae812400da029807200e901ce039807400dd02d0036c056801002d200000b60107⟩, ⟨0x1d60e106002c412208703e81c409a049,11,0x2500110134010001e00b200d7000001b407380db⟩, ⟨0x1fd07803ac1b00c005a82c4132091,8,0x1f6038c0a0813c0298052c07f00ff⟩, ⟨0x1bd60fe03ac1c20d103e013c09a041,4,0xf8057c0668163⟩, ⟨0x13288c04421e008003fc1d60e106e03601880a004a0248118060,13,0xeb00e603a806f8119022a03d80560105023e02b40388100⟩, ⟨0x1b2213289604602210ff07f03c00f007583841b00d1062028012809204601f00e2064030016809e04d0248110082030,33,0x11701a6044c0890114023005c40428083017c01b00b58093014802d00b080c1019801f008e011d023e03080b0012502b605640ab8123014c04c409b8170⟩, ⟨0x1d60e106c0300162099043818009e041,50,0x66009e02be05c80840146029c050c09e813c027404ec06b009700b400e0014001d026a05c00b780ec0238035c03680a601c803a407380e601c003740568010004c0000038810002a403400b7016d02d805a00838127024002740b480db⟩, ⟨0x29a0eb038813c09204401a8030010005,19,0x2d00b0801a00600304001013002c604cc09a811c023a047c061015b02b2055c0918015⟩, ⟨0x1a6e07583841b00c0058821c0c004f,47,0xc009780b5007a012404b8038005005d00238048001a01180218009008205cc04e811c023a03080b1012602b2055c0918013014c039c06d8010004c0000038815201a005b80b6816c02d205a00838127024001e80aa8121⟩, ⟨0xd3703ac1c20d806002c410e060,47,0x13001b0038014e027c0238048002c010c020816f026a04a80660163013c057c0ae00a202ea01d80aa807a0242055c09180a601d2039c07400db00200098080001500e20548068016e02da05b00b48168020e049c0900000⟩, ⟨0x3ac1c20d806002c410e060,88,0x1da040807b00d4010200ac03c810902aa045807d00410208040c00480fd00d800c405600fb016c02d40a38141029005140a20139005005bc0a6814c0296052408d0137026a04c406200c60198033c0b18029013c057c04e809202b8028c0ad015802ec04000a900d002dc00980b6810701fc03fc08e011d01700308093812002ba04900b101260002000003680a601c803a407380e601c203a006e816801b602b40b4816c⟩, ⟨0x3ac1c20d8058821c0c0048,57,0xd6027801040a5801700f603240680084014201b003500a4016a00a009b81350258058c04f015f00c002740ae005902aa028c0ad0121011a023808e011d0246049c090015d02480588093000000da029807200e901ce039807400dd01b602b40b4816c01f803940bb8168⟩, ⟨0x7583841a20c105882440fa0710278134092005,36,0x18604a002b801902a401ec0598071010800c00ba006b0014025009b013000b204d0099813202420590050802a01700308093812002ba049003680a601ce00400728026⟩, ⟨0x1a6e1560a403300eb06c03301820b1054028013208804381a009a049,15,0x17000d807001d80370043007b01ac049c090000000da03f002c8121⟩, ⟨0x7f02000eb070833018207c03881700a004f0268124010005,18,0x5a0161005000c0060813502620324065011c023a047c061015b02b2055c0918026⟩, ⟨0x6c8b4dc2ac14806d01fa0eb070837c1820b105202440d004d0248104032005,24,0xea03540280051009c03d407b806f00e001c400d80530088010c043015902ae048c03680fc02aa016409080e5⟩, ⟨0x1a6e15603ac16209103401240880400148064018005,8,0x1c01c40958152002e01ec0938120⟩, ⟨0x6f5b4dc1e00da04001d60e106c03041620a404881f00d00600268124032005,20,0x15805f008d015f019c058c0600160024a030808f80e4015a05f402c812101ca03400130010⟩, ⟨0xd3703ac1c20d8058821c0c004f,45,0x8a00ba00e00170137026a04c40bf008402fa010407c817a028e050809f813c029a052c0bd800a00be01640aa812101c8039c06e80ad00200394013009d01a001a00bc817802d205a0000006d014c036c0bb816c⟩, ⟨0x3ac1c20d8058821c0c004f,59,0x358020807b00b00210005000900d800c405b00b502780514014014b029204dc09a81310192058c0af809202b805680ac017f00d003400bc809d0238047405c01220184049c090015d02480588093006d014c039007380e601ba036c056816c01f803940bb8168004c05e00b48000⟩, ⟨0x1d60e106c02c410e060,62,0xe00b500880210014004100f6027c037010102a4022c06480d000e001c40170164003c00740050137026a04c4096005902aa058c090809e02be0560049015c014602880c0002602f003940bb816c02d2047008e81270240057409201570246058809300d7000001b405300e901ce03a00b400db⟩, ⟨0xd370a443fa14007803ac1b00c005882440e2061,16,0x8205bc021010000a801f403b015100f4041c093812000da054c0aa8121⟩, ⟨0x1d60e106c02c410e04c,57,0x15100f6040001280da01dc031802080910094007c02c80e5030404f00a581060198033c097012d02ca058c0aa80950172057c090815c011a056004c009b0138049c090015d0248055c0918162024c000003680a601c803a407380e601d005a005880af01b6054c0590181⟩, ⟨0x3ac1c20d80688300162091038018409a005,55,0x5a80a7007200c801f809d00cc01c605bc0208016011e025c02c805402aa00e001c801d00f4048409c0135025402340ac01630144009c0ad00c102b802dc05c811f017003080af015b02b2055c09180a601d2039c07300e80162004005000710200054408380b2⟩, ⟨0x3ac1c20d806002c410e07d,10,0xb7016600da039c0c20183030205a006d8000⟩, ⟨0x10007803ac1c20d8064030016209103e01c40c2048,13,0x182025c03300b1815f02b80568046808e0246057409200b2⟩, ⟨0x69b81d60cc04001fc0e205c028013c09a04402080fc06000c,4,0xc600dc03100a5⟩, ⟨0x1a6e08003c01d60e106f03601800b104881f80f80710308134092005,36,0x29c04e806900e3019001040658059008a060800e812e018e04780600160024a030808f806d02a001c40800151016405540908076020e049c090007d00ee014c02a007a⟩, ⟨0x69b82000f007583841bc0d806703301800b104881f00e20610280134092005,17,0x15c00480288031818700c40620029805400fa01e80ab812300da00400500026⟩, ⟨0x1d60e106c0300162087,41,0x880120022404b80b5007000a009a813102c602540af815c014605680ac0189004c06180c28184023804740ae812402c4049805300e901ce03980740168016202c006d8010000002800c18181⟩, ⟨0xeb0708344150091038018409a005,41,0x5e01680078016808f0014025c02c8038024204d4098808d02b0058c051002702b403040ae00b7017402e408e011d023e02e0061012602bc056c0ac81570246029807480e701cc03a000800a0⟩, ⟨0x1d60e106c02c410e048,49,0x5b003001ec0540055010801b005b00b5028a00a00a48137026a04a8064816302be01800ae005902b404840b3008d011c047008e812302ba04900b1012600da029807380e60162053c05900a0031603940c50183030205a006d8000⟩, ⟨0x3ac1c20d106082c412207d0308134092005,13,0xa202b805e40118157024601b405300e701d002800c580e5⟩, ⟨0x37ada6e07583841bc0cc06082c412207c03881840a004f026811008200c,10,0xc380c700a60150042008700da054005900a0⟩, ⟨0x69b852219807583601820b1050024410e068024811008000c,13,0xd9020001040a8817d00f600000a9814f02aa016409080e5⟩, ⟨0x69b81d60e106c02c410e04f,37,0x8a00d800e00178137026a04c40c70084031e04f00a5817b00da029807200e7016402c40580010014000980c6805f0316060c0c080db0014016409080e5031405a0000018c⟩, ⟨0x34dc0eb0708360162087,39,0x104037004a00e00078083001d0262033c064816302be0570051019000be01640aa8121024e04800ab812301ae029807400b102a602c80c580e5031a06300c50183030205a006d8000⟩, ⟨0xeb0708360162087,38,0x4400900112025c05a8038005004d40988163012a057c0ae00a302b405600c880260318062c072818a014000400c1818101d0039c0b4011c023a05740920162024c000005300db⟩, ⟨0x7583841800b1048021c098048,42,0x7900c60018003c0948067007603300b180a302a802f0086008202aa057004e007a02420230046808e01bc048c0ae812401ae004c000006d014c0444085019201b605280a000e2017a026407f00ff⟩, ⟨0x1a6e08803ac1800900280124060005,8,0x780550005815500f4048406f0035⟩, ⟨0xeb07083341800b1048021c0e2049,37,0x4001e400cc00480c6000e019804a815c014605680ac0194025203300b180bc0218057409201560244035c009800000da029805481110324036c0a5014001c402f407f00ff⟩, ⟨0x3ac1c20c0058824010e04c,19,0x58c094815f032805700ac009b013806540c9809902ba04900ab8123000001b405300db⟩, ⟨0x1d60e106002c410e04c,46,0x29007f00e20314027815201e400fc09700d0008200240b1806500ec0554003815f00f4048404900ab02b802340ac00980136027007400e7032c041c093812002ba04900ab8123000001b405300a9015c04280c900db⟩, ⟨0x3ac1c20b1048021c098048,42,0x3380c90176026806280f101e403bc006000f025200ec0b180a302a802e40af810c021a05540ae009c02420230046808e01bc048c0ae812401ae004c000006d014c043c08801110214064806d8197⟩, ⟨0x19b8075838419a0b1048021c0e0049,43,0x2d00190003017e00f8079000602ce04c40948163014403040ae00b7017402e4086010d0238047408f80b8018404980af015b02b2055c091806d014c036c054819200680378007803b02a8004c06b8000⟩, ⟨0xcdc03ac1c20b1048021c0e004c,32,0x18a0258079000702ce0260094810e02c602e40af815c0136066400780340076055006f015d0248055c09180d70026000003680a601b602a40c90198⟩, ⟨0x3ac1c20b1048021c0e004c,12,0x17204340ae009c02b4056009081550334057409200db⟩, ⟨0x6c8b3700eb07082c413209004381c409e049,36,0x27c0134079803a01e80360016001100d2001408980f201e003bc090010b02b2055c091806d014c02a4087811001f0064806d80bd00680378007803b02a8004c06b8000⟩, ⟨0x36459b8075838419c0b1048021c0e2049,27,0x1000a00050082004802b019c014405680ae0157024601b405300a90214064806d80bd00680378007803b02a8004c06b8000⟩, ⟨0x19b8075838419c0b1048021c0e2049,30,0x5500f10010059c0510129000e058c04a815f033a047008e815702460588093006d014c036c054819200680378007803b02a8004c06b8000⟩]
def os : List (Nat × Nat) := [(365,0x7583841b00c0058821c0c0048), (366,0x1d60e106002c412208703e81c409a049), (367,0x1fd07803ac1b00c005a82c4132091), (368,0x1bd60fe03ac1c20d103e013c09a041), (369,0x13288c04421e008003fc1d60e106e03601880a004a0248118060), (370,0x1b2213289604602210ff07f03c00f007583841b00d1062028012809204601f00e2064030016809e04d0248110082030), (371,0x1d60e106c0300162099043818009e041), (372,0x29a0eb038813c09204401a8030010005), (373,0x1a6e07583841b00c0058821c0c004f), (374,0xd3703ac1c20d806002c410e060), (375,0x3ac1c20d806002c410e060), (376,0x3ac1c20d8058821c0c0048), (377,0x7583841a20c105882440fa0710278134092005), (378,0x1a6e1560a403300eb06c03301820b1054028013208804381a009a049), (379,0x7f02000eb070833018207c03881700a004f0268124010005), (380,0x6c8b4dc2ac14806d01fa0eb070837c1820b105202440d004d0248104032005), (381,0x1a6e15603ac16209103401240880400148064018005), (382,0x6f5b4dc1e00da04001d60e106c03041620a404881f00d00600268124032005), (383,0xd3703ac1c20d8058821c0c004f), (384,0x3ac1c20d8058821c0c004f), (385,0x1d60e106c02c410e060), (386,0xd370a443fa14007803ac1b00c005882440e2061), (387,0x1d60e106c02c410e04c), (388,0x3ac1c20d80688300162091038018409a005), (389,0x3ac1c20d806002c410e07d), (390,0x10007803ac1c20d8064030016209103e01c40c2048), (391,0x69b81d60cc04001fc0e205c028013c09a04402080fc06000c), (392,0x1a6e08003c01d60e106f03601800b104881f80f80710308134092005), (393,0x69b82000f007583841bc0d806703301800b104881f00e20610280134092005), (394,0x1d60e106c0300162087), (395,0xeb0708344150091038018409a005), (396,0x1d60e106c02c410e048), (397,0x3ac1c20d106082c412207d0308134092005), (398,0x37ada6e07583841bc0cc06082c412207c03881840a004f026811008200c), (399,0x69b852219807583601820b1050024410e068024811008000c), (400,0x69b81d60e106c02c410e04f), (401,0x34dc0eb0708360162087), (402,0xeb0708360162087), (403,0x7583841800b1048021c098048), (404,0x1a6e08803ac1800900280124060005), (405,0xeb07083341800b1048021c0e2049), (406,0x3ac1c20c0058824010e04c), (407,0x1d60e106002c410e04c), (408,0x3ac1c20b1048021c098048), (409,0x19b8075838419a0b1048021c0e0049), (410,0xcdc03ac1c20b1048021c0e004c), (411,0x3ac1c20b1048021c0e004c), (412,0x6c8b3700eb07082c413209004381c409e049), (413,0x36459b8075838419c0b1048021c0e2049), (414,0x19b8075838419c0b1048021c0e2049)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 365 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1d68d8c6522ee16c8b544d626613109384822180f687683ae1d30e9074039c18f0a684c426012b0918474238111088043c21810307f03f41f20f407903b81d40e3067833817e0bd05982b0148090046022410e08604001e80ee06903381580a404602280cc056028 else (if page<2 then 0x432a1850bc85942b213d0988324129fe8ed67643a59c80e006f93791b98d8c69b34d1a64d2c6943499a28d0e64732318c4c5a5fe2f997c4bdc5db2e69718b8a5c32971470a2e50726592bc8fa476234116089842b2120ff47f83fb1fd0fcc7e23ed1f30f7c7b43d8 else 0x5ac2d5d6a8b535a82d2968eb1e5852bbd59aacc562ab0d578abb55d2ae554aa9a52c28a5424a094e527113349984c4a6212c895f4ae254d2a094a4a4a51523690e47f23d11e68f2477a3b11d08e547223491a28c645ea2e116488a440a1fd0f0873438a1a90ce866)) else (if page<4 then 0x7b63d55e44f157863be9db4ec87593a7dd3ae8873f39cdce0e6e7363979c58e0a6fe3785b9adcb6e4b715b72db46d63655ae0d4769634899c4cbc64f3225910c79637b0dd7e8bf35f82fb17cabc95e3af19788bc35e12edd76cb995ca2df16f4b785b82d8d6b4b59 else (if page<5 then 0x934c98a4c125d92e496e4ab22790a484a3b71d98ebc75639b1c98e3c6ea34118d8c445ce2cd1518a6c4ca26112f89644ae255127893449622d10e87b43961bb0da865431a18b0b6855c28614109f84f423e10507f83b4162079021807bff1fcafc97e33f05f48f9e else 0x13c99e24efa7773b59d5ce9673f3949b84db26d736a9b4cd9e6c93639b0cd7e6bd35d9adcd4269d34c99eccd266732f995cc56627312988cc4261f30596ecb6e5832a99524a1e4f927a))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4977 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4977 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4977 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4977 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4977 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 36, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4977 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 356) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4977 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4977) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg356 : ∀ k : Fin 1, 4977 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 5019 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (356+k.val)-4977) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 357) : 4977 ≤ seedRef (i) ∧ seedRef (i) < 5019 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4977) := by
  have h := origin1Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4977 ≤ i) (hi : i < 5019) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4977) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4977+(i-4977)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4977) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg357 : ∀ k : Fin 8, 5019 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 5066 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (357+k.val)-5019) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 365) : 5019 ≤ seedRef (i) ∧ seedRef (i) < 5066 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5019) := by
  have h := origin2Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5019 ≤ i) (hi : i < 5066) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-5019) := by
  simpa only [show 5019+(i-5019)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-5019) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5066, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs356 : i < 356
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs357 : i < 357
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State3]
  by_cases h : i<5066
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5066 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5066) hj
    change Sat f (wantedMask (i-5066))
    rw [q]
    exact outGood f good _ hj
