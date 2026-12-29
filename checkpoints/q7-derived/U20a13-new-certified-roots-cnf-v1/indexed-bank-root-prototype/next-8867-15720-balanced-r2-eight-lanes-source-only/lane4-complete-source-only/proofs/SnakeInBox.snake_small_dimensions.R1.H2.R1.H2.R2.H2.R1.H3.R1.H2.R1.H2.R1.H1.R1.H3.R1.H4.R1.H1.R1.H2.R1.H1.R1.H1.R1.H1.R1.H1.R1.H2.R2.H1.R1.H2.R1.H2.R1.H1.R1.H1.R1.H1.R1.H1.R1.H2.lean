import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0xdeb819409202900a0030010005, 0x8883ac100071034014009e03000a0030010005, 0x4441d606802c014009e04900a0030010005, 0x1bd703281600a004900a0030010005, 0x1b2307581a00b00500278124010005, 0x148044012005, 0x54012005, 0x248064012005, 0x94012005, 0x2480a4012005, 0x114012005, 0x337011004c02401140500180044018005, 0x4401a005, 0x13401a005, 0x4400e2061018004401c005, 0x2e20cc03601700a004d0180080022005, 0x2200eb06703201300710180080022005, 0x26005, 0xd402a005, 0x15402a005, 0x4600f20490208080032005, 0x4600b004902080d4032005, 0x34dc2ac09403ac1620910340100032005, 0x3280a404a005, 0x37ae04d02480d4052005, 0xa401a00b00500268124052005, 0xd9183ac0e20580278124052005, 0xdeb81f40a004d01e00c005a005, 0x6c8c1d60b403c81c409e04902080d4060005, 0x6c8c1d60cc03e81c40c205c0280134060005, 0x1b52d91e9b826810007e83e41e00eb06e03601900bc05c02a0082005, 0x26812408a005, 0x32812408a005, 0x6b234da0e1068824408a005, 0x3591a6d066032008a005, 0xa603300e206502e014009a005, 0x10e831814c096047022010e006, 0x4400a00300100044018008, 0x22006102680c0022008, 0xcdc04601300380100058028008, 0x9402a00d003801800a4048008, 0xa4019c0a004f0248110052008, 0x5200d00500248118088008, 0x5200ce0580280124088008, 0x5200d00580280124088008, 0x490090044014009, 0x32ec0920480124024009, 0x3757ac9cf384001d60e807083601980c0058824010e05c0268124040009, 0x112009, 0x35380eb0640248120009, 0x1d600b, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0x35381100758320180090043814006000c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0xab4298081028013408800c, 0x6f5f4dd9b807583841b00cc0640300162090043817009e00c, 0x27807c02200f, 0x2f813c09600f, 0x37813c09600f, 0x11e00f, 0x19760490240024010, 0x35380eb0708344090010, 0xcbb0240114010, 0x184042011, 0x9a02d00e803c01c00d4048014, 0x66e03300d805c028010e015, 0x12e017, 0xcdd65dc130018, 0x66e0130018, 0x104042019, 0xa0030010004101e00d4060019, 0x2080e406a019, 0x3645ac702d0164092019, 0x308164092019, 0x3c8164092019, 0x13601b, 0x19b80cf037814009a04c823810e01e, 0x6781bc0be04f825811c01e, 0x66e013c01e, 0x49e01e, 0x10404201f, 0xa0030010004101e00e0060020, 0x1d60b1048810407c020, 0x184082021, 0x337409804802280c2021, 0x6f5c0e806c0340194088024, 0x6c8c3f01c80e206a034810007583601980c905e02e015208704001f00e2067028013c060028, 0xd403a01700a90530290110028, 0x6798150028, 0x4b2028, 0x348194092029, 0x960152029, 0x34dc0eb03f810407e02c, 0x37afb221560a4049c0eb066030010004902080f8078030, 0x5f02e00fc04001f40e206502e0140078030, 0x1b2307581f40e2068028013c082030, 0xb801e40e2067030814009e030, 0x36a017007582000fa071034014009e030, 0x1b2307582000fa071034014009e030, 0x101075838418207c038814009e030, 0x19b8088027812008a04381c409e030, 0x5c0100071036019c0a0030, 0x5c00e206e03601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0xd3703ac168034, 0xd3709c03f810007c83ac1c2034, 0x4ca034, 0x2080e406e035, 0x7a82f416a035, 0x34dc0c105f82b013e036, 0xd3703ac16c036, 0x3f81dc0ce037, 0x9940ea039, 0x67984e01980a004401c20d80588240114087040014008203c, 0x15509c008203d, 0x15509380fa03d, 0xbf03f810007f03b01b80bc03e, 0x4081fc08203f, 0x17e03f, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x6c882020eb068813c09a041, 0x4081c40c2041, 0x4081fc0e2041, 0x12c07f01fc0f00758384102041, 0x6082e4162041, 0xa401e40ce058028013c092044, 0x33813c092047, 0x1640ae047, 0x1bc0ce047, 0x3591a6d0708344098048, 0x34de0eb07083440e0048, 0x37540eb07083440e0048, 0xd4e69b4190048, 0xd6569bc190048, 0x1ac903081680b2049, 0x3645ac703c81680b2049, 0x3c81a40b2049, 0x21407581c40d2049, 0x1b2307581c40d2049, 0x192049, 0x2d813c09a04b, 0x3595a9b067033009c04c, 0x7583841800b1048021c0e004c, 0x2000f107583841b00c1058824010e04c, 0x1fd07583701b00d406683281900b8050026411004c, 0xd646a6c19804c, 0xd656a7419804c, 0xeb068817409e04d, 0x1840ba04d, 0x3e81b40ca04d, 0x3e81c40da04d, 0x37540f107583841800b1048021c0e004d, 0x4001e20eb07083601820b1048021c0e004d, 0xa4419a04d, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3881bc0ce04f, 0x3f81c40de04f, 0x1a2051, 0x75834412207003001680ac054, 0x7082040c2059, 0x1f40c205d, 0x35920eb06882440e0060, 0x11087802000f207083701b00d4050027c124060, 0xf004001c20de06e0360140060, 0x522060, 0x4081f40e2061, 0x4081fc0e2061, 0x708344142061, 0x7083741a2061, 0x70837c1a2061, 0x8083841a2061, 0xa401c2061, 0x20503901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1b7cda683c00e006a, 0x1d606b, 0x4081f40e206d, 0x7e81f40ea06d, 0xd9183c01d6070, 0xdbf6d441e0070, 0x1e2071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x7e82040fa075, 0x6c8c1fa0f507582d40f8078, 0xd9183e01d6078, 0x1ba907f03f00fc07c, 0x364610007c83ac1d00d805e02e016a07c, 0x7f02000fd075838418207c, 0x6eac3f8100075838418207c, 0x6f583f8100075838418207c, 0x37561fc08003ac1c207c, 0x37ac1fc08003ac1c207c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x1bab13809901fe07c, 0x55a07c, 0xab01fa07d, 0xdd587f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0x6eac1fc07e, 0x202081, 0xcc03601700a004f8264110087, 0x1560aa852027012c06601b00cc0500264110087, 0x548264112087, 0x6482a4112087, 0x126087, 0x6601b00b80500264128087, 0xcc03e41b00a9050026412c087, 0x4f826412e087, 0x6b826412e087, 0x270132026412e087, 0x3300d805b82a4132087, 0x31c14e087, 0xeb0708340162087, 0x6601b00b80500264128088, 0x2aa12706601b00a9050026412c088, 0x2ac15506601b00a9050026412c088, 0x3300d805c026412c088, 0x7201d00d80648318188088, 0x6882c4122089, 0x1d608b, 0x4420df06e02f01740a004f025012408c, 0x6882c412208d, 0x6882c412208f, 0x6c01e00b105702b0150090, 0x6c01e00c005882b8158090, 0x3300d805a82a4132091, 0x384142091, 0x6082c4152091, 0x708344192091, 0x70834419a091, 0x70834419e091, 0x7883841a2091, 0x4600f206d03581a8092, 0x8841e80dc06c0354188094, 0x2d4132095, 0x354132095, 0x136095, 0x8741f40de06e036c19409a, 0x1ba09b, 0x2900f004001fe0e106e036014009f, 0x7f830417e09f, 0x1a407202d01580a5, 0x7482c41520a7, 0x6c01e00c005882b81580a8, 0x4b20a8, 0x6082e41620a9, 0x7c82e416a0a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x7883a41a20b1, 0x4ca0b4, 0x7e83d41aa0b5, 0x7e83e41ea0b5, 0x7e02000f907a03a01b00b8, 0x1d60bb, 0x1560aa81fa0bd, 0x4e20c0, 0x1c407203301900c5, 0x1c407203501980c5, 0x38c0e606b03381900c7, 0x70834419a0c9, 0x70834419e0c9, 0x7883841a20c9, 0x1d60cb, 0x70834419e0cd, 0x7883841a20cd, 0x7883841a20cf, 0x70837c1ba0d1, 0xd6483681ac0d4, 0x7e83e41ea0d5, 0x7f83841be0d7, 0x7f83841be0db, 0x3f41c20dd, 0x8083fc1fa0e1, 0x1d60e5, 0x1d60e7, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x408111, 0x410111, 0x418111, 0x42a111, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae141, 0x41a149, 0x37ae149, 0x40814d, 0x41214d, 0x42a14d, 0x37ae14d, 0x428171, 0x37ae171, 0x42817d, 0x37ae17f, 0x438199, 0x440199, 0x44a199, 0x462199, 0x43a19f, 0x44a1a5, 0x44a1a9, 0x4401b1, 0x4481b1, 0x4521b1, 0x4421c5, 0x44a1c5, 0x43a1c7, 0x44a1c9, 0x4481e1, 0x45a1e1, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x43a1ff, 0x15509c04c824e, 0x52224f, 0x522259, 0xa444e0264, 0x1560aa84e0264, 0x55a291, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0x33cc2aa08803041720b104c8140022005, 0x3ac1c20d8058824010e060, 0xf0075832012008703801840a0030, 0x7583841b00cd06002c4120087]
def ts : List Step := [⟨0xd6403ac1c20d1067032012409004001f40e204c018008002200c,18,0xb500650182024009e016c026004c40138033014202200b181230184058009380a5⟩, ⟨0x19e607583841b00cd058824010e07d,52,0x288050002800d6007801a002780a2006c00cc004003202da00fc013800d002004c40b6016802ca05c403c00a8015a03a4095812402cc04a005780b102b00280059811702de046008980a501c401b00b8000e008601000ae815e0026000006d016e⟩, ⟨0x1ac8cf303ac1c20d806682c4120087,45,0xa700060010022810301da05240a1015402a6024006501300262009c01980a10110058c083010702c0049c05780b2014002cc08b816f0230044c05280e200d805c00070043008005740af0013000003680b70172⟩, ⟨0xcf303ac1c20d806682c4120087,39,0x25c07c803201b605b40a10027001a054c09880cb02d805a00b2817302e4010c007004002ba057807481160256049006d0013000001b005280af016402c008980e2014002cc0b70170⟩, ⟨0x1b2307581f40e2068030814009e030,2,0x3300ad⟩, ⟨0xfe83ac1b80d806683201700a9050026410e04c,7,0x25c07c80d801b604580a10153⟩, ⟨0x3ac1c20d806682c4120087,47,0x180268009008e0108009005802ec040c076814902a8032c0ba813102d802440b401650144058c0460161024a05d00b8016f022e04600500113020c041c07481660250057c093000000d8029405980af016402c00b700e2⟩, ⟨0x7583841b00c9058824010e070,55,0xd8027807800a0032c0a201520280050407200dd00a400f001f805c006a001c0040032001a010c014009b001e0104098815e014202600b1816c024a05940450089017603a4095812402c0049c000006c014a02bc05900b102b002cc0b701770124045408a00e2⟩, ⟨0x7583841b00c9058824010e04c,56,0x6c013c03c00a800a0032c0a2015202800504072005c01ba001c0040032007800fc0068068004e0040098816c02bc05a0021800e024a059402081610130025004c80e9025604900b3012802c0049c000006c014a02bc05900b102b002cc0b70177012404500710178⟩, ⟨0x17007e033010007d03881940b805002680f0060005,4,0x27c04e80310025⟩, ⟨0x3ac1c20d106601f40e20610268120060005,28,0x18009c01c812d027002d00bd00690022010c020816302ca007c03c00d1013a02b405c00c202560490052815c02b002cc007809b⟩, ⟨0x1a6e07583841b00c906002c4120087,31,0x1d809a8131019805080a9008000ee05200a3807d01dc043c083010701d204ac09200a5016404540bd817902f002480bb816e01c401b00000125⟩, ⟨0x36a1ac808803ac1c20d806482c4120087,70,0x3c8074015c00f401f00b5018c00e001280fe00e401ec09f813b00a20320065014402a405000a080e602da03740060032007800fc0068068004e004008300e9024204880958124018005a409480c2024605900b100a5016402c4007809b02f605e40bc017700d80000050811402c0049c0218041012403880b7015e024a05f00b08163⟩, ⟨0x1baad6403ac1c20d806482c4120087,68,0x1c2039c02d811101fe0470085810c020a02f8081805f01b2019007680b5029205400a6814b028c0514012815402a604f009c80ca019a04c0097013102fa05a80608106020e048409100c002d204a4061012302c8058805280b202b202cc08a809b02f605e40bc009202ee05b80360000014204500710160024e05f00b08163⟩, ⟨0xd6403ac1c20d806482c4120087,47,0x39406e803201da0034034002702920508098815402a605b0064817e02f805780218125008205840508163020c041c074812b0248058009380a5015e02c80ae00b3022a0450007817b02f205e0049017702dc03880360000⟩, ⟨0x35922ac10e86601d60de06e03601700a90500264110087,10,0x8d80fb01bc03e407d00e501b604580958124⟩, ⟨0x19b8088026012008a043814006000c,6,0x20000d02ba03680098000⟩, ⟨0x3ac1c20d806482c4120087,76,0x212033c063807e01a8041404000ae018a016803200a202c204940af01810300040c02f80d901da03b805b014902a005340a58146028a0508012810e02a8054c0a8813d027604c406700cb02d805a00b2817f02f6026c007817902f0045008a8092020c041c0748121024404ac0920166025005ac095000000d8029405780b2016002c4071015c02b202cc0b70177⟩, ⟨0x7583841b00b1048021c0e004c,9,0x96012a02c80b7818202dc0294071006c⟩, ⟨0xd3703ac1c20d8058824010e070,24,0x2bc00ec09281770136028801b813102d802780078000013e060c059011902de06080b700a500d803880b30128⟩, ⟨0x7583841b00b1048021c0e0009,32,0xae00c403e015e02ba00c008301660250036800981770210026c0b18037026205b004f000f0000027c0c1816f030402c80b700a500d802240c200e2⟩, ⟨0x3ac1c20d8058824010e070,44,0x16c00b40028185011a024c01c0021011206100b280a202c600dc00a013b026e04c4037816c02b40278087809f0136003c0c1811902de04840910166025005ac095000000d8029405980b202dc03880bb8182⟩, ⟨0xeb06603201200870308140098030,22,0x138043001c0100098815d02d805780b4012502ca00cc0b08098013205980940160024e03680098000⟩, ⟨0x35900eb07083301900b1048021c0e2061,44,0xd6021c05380b502d400b001700250182024009e0136027205b0098012f025c04c4014004002ba0578092808b0066058401201630242048809180c202c805880b0012701b4004c000009b030e0294071006c⟩, ⟨0x1ac915608743300eb06f03701b00b80548280132087,2,0xc000d8⟩, ⟨0x88018409a049018004802200a,2,0x14002f⟩, ⟨0x1d60e106c02c4120087,62,0x16804d0012011c021018a00420230092815e0302062408180ed01dc02d80a48142004a05500a98151027604dc09880cb02d8007c0b401650310026c0078187017a06180c1017702b802c405800b2015e02cc0b70106020e03a4090812200680598094015f024c05ac0950013000001b005280e2⟩, ⟨0x1bab08083f41c2071034014009e030,7,0x29006a006b0240035409e816c⟩, ⟨0x7583841b00c0058821c0c004c,79,0x980890100023a0430082004601a8031006280290102005802580090094012402400ef015604040a7814902a005080a6015502a8054c0a880cb03180050084806f023e056c06700d000c601dc03e810f020c041c091012b02480004000006c014a03c007a80ec01d0025007a0091011603c8054815e024a058404c8166025004c809a816c02d0059404c00f3031603880b00127⟩, ⟨0x36461010758384182071034014009e030,3,0x19803380d5⟩, ⟨0x6c8c1d60a803e81c40a004f02480c0052005,27,0x4b00ad80c300ea01640150019004402d8051806a017201f8033006302420488095812402d604a80488133027a05b00b4000b⟩, ⟨0x6c8f4dc2ac14806602000fd07803ac1b80d806603201820b1054028013208804381c409e049,20,0x3c01b407c00c501c60080041807e01ae05ac095000000d804d00b60168020404380958124⟩, ⟨0x3ac1c20d8058821c0c004c,54,0x1000c50106013800c0048032005080a9810e023e032406700d0031e063800e005c01e2063409a013302d805780b40091024a02a40b2808b02c2025004c0099025604900b3012802c0049c0b5812a000001b005280f001ea03cc07900f401d0062c07100ac⟩, ⟨0x1a6e14806602680eb06c03301800a004c824411008703e81b4092009,21,0x4400e002e8039806d0258038007780d700b80174005800a00100000092807700fa043c0958124⟩, ⟨0xdbee9b852019807583601980c0050026412208804381f40da067028013c092044,20,0x1be042406e00ef017e0170047802b005800b40c90134026e05b00608123018404940878085⟩, ⟨0x1babd3707f82000f9075830016209104000d4058020,15,0x1cc069007000c001ec02a805600d804d40b6007700fa043c0958124⟩, ⟨0xdd5ec8b4dc2ac14806642000f907583841b80d80660300162091040012406a02c,22,0x6a006001fa0184029005300a8065003600f002d80578092807700fa043c095812402ac05000a70142⟩, ⟨0x1babd9169b85582580fe06642000f907803ac1c20dc06c03301880c00588250124091046018009202c,25,0xf700e203d8075011e023a03f404101950156043409180f0015801f40a08143029c0508037010902b6043c0958124⟩, ⟨0xdd5e9b83fc19e08003e41d60e106e8300162099048821c06a02c,15,0x34c03d007b0328015802a0050023403f007800ec01c40578092807d⟩, ⟨0x1babd9169b85582580fe06642000f907803ac1c20dc06c03301880c00588264124091046018009202c,7,0x3e0084819602b604ac092010f⟩, ⟨0x4b01fc0cc83e41d60e106c030016209904381c00c002c,63,0x3dc08500f9021202a80ab805200a601500ca003a025806600cb806e0256049006d00a501e003ac00780230000022c09d816c018202dc0b3816402c402e009180c202bc0494087807f00fa05840b180a1015203d00b00127032202ec07a814402ac05000a70142022005280a080f2024203cc0c580e2⟩, ⟨0x3645ac70a401e40ce05a028013c092044,2,0x470084⟩, ⟨0x7f01d60e106c030016209904381f40e0060,58,0x2e801a033201b803f801d00ee01f4087812b024801b005f819a012600e009b80bb032602d404e0121024402f00950039027605b006081230184003c04d0191011603c80b08163014203d001180a9000002dc0b3816402c4058009380f5017002b007400f301e0062c05280e2⟩, ⟨0x1d60e106c030016209904381f40e0060,43,0x5480cd8141032603c007400ac02c2022c0b180f2016a027001c813b02d8030405b81670170048c061000f01e6008c000009a014202a407a0191014a05900b10160024e048409100bc025403d40c580e2⟩, ⟨0xeb07083601800b104381f40e0060,47,0xb402600090090067005a809c0242048805d80bc0254022c079013700720578092816102c6024c01c009a004604ec0b600c1016e059c0b2016201ea02e009180c2014a03cc00780000322028405480f4031603880b00127⟩, ⟨0x7583841b00c0058821c0e0060,57,0x1700980120077810102920508084806f02a8054c0ad80cb01a0067403f807d021e0418083812b024802ec04580f202640578092816102c6024c01c009a004604ec0b600c1016e059c0b2016201ea02e009180c2014a03cc00780000322028405480f4031603880b00127⟩, ⟨0x3ac1c20d8058821c0e0060,50,0x530086002a006c016000200bc02d4015800b00b803c40cf00930070049409d81370134022c0b0816c0142008c0b180c1015202dc05e01210244048c05c00c20254059c0b2016202c0049c05280f501e603c807a018b01c4003c0c88000⟩]
def os : List (Nat × Nat) := [(369,0xd6403ac1c20d1067032012409004001f40e204c018008002200c), (370,0x19e607583841b00cd058824010e07d), (371,0x1ac8cf303ac1c20d806682c4120087), (372,0xcf303ac1c20d806682c4120087), (373,0x1b2307581f40e2068030814009e030), (374,0xfe83ac1b80d806683201700a9050026410e04c), (375,0x3ac1c20d806682c4120087), (376,0x7583841b00c9058824010e070), (377,0x7583841b00c9058824010e04c), (378,0x17007e033010007d03881940b805002680f0060005), (379,0x3ac1c20d106601f40e20610268120060005), (380,0x1a6e07583841b00c906002c4120087), (381,0x36a1ac808803ac1c20d806482c4120087), (382,0x1baad6403ac1c20d806482c4120087), (383,0xd6403ac1c20d806482c4120087), (384,0x35922ac10e86601d60de06e03601700a90500264110087), (385,0x19b8088026012008a043814006000c), (386,0x3ac1c20d806482c4120087), (387,0x7583841b00b1048021c0e004c), (388,0xd3703ac1c20d8058824010e070), (389,0x7583841b00b1048021c0e0009), (390,0x3ac1c20d8058824010e070), (391,0xeb06603201200870308140098030), (392,0x35900eb07083301900b1048021c0e2061), (393,0x1ac915608743300eb06f03701b00b80548280132087), (394,0x88018409a049018004802200a), (395,0x1d60e106c02c4120087), (396,0x1bab08083f41c2071034014009e030), (397,0x7583841b00c0058821c0c004c), (398,0x36461010758384182071034014009e030), (399,0x6c8c1d60a803e81c40a004f02480c0052005), (400,0x6c8f4dc2ac14806602000fd07803ac1b80d806603201820b1054028013208804381c409e049), (401,0x3ac1c20d8058821c0c004c), (402,0x1a6e14806602680eb06c03301800a004c824411008703e81b4092009), (403,0xdbee9b852019807583601980c0050026412208804381f40da067028013c092044), (404,0x1babd3707f82000f9075830016209104000d4058020), (405,0xdd5ec8b4dc2ac14806642000f907583841b80d80660300162091040012406a02c), (406,0x1babd9169b85582580fe06642000f907803ac1c20dc06c03301880c00588250124091046018009202c), (407,0xdd5e9b83fc19e08003e41d60e106e8300162099048821c06a02c), (408,0x1babd9169b85582580fe06642000f907803ac1c20dc06c03301880c00588264124091046018009202c), (409,0x4b01fc0cc83e41d60e106c030016209904381c00c002c), (410,0x3645ac70a401e40ce05a028013c092044), (411,0x7f01d60e106c030016209904381f40e0060), (412,0x1d60e106c030016209904381f40e0060), (413,0xeb07083601800b104381f40e0060), (414,0x7583841b00c0058821c0e0060), (415,0x3ac1c20d8058821c0e0060)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 369 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x16a8b445a02b013989b44d6266131893848a24110d88683fe1ed0ee87543a81d00e707243521a40cc0534256124091847c23a11c08804202080fe07e83e41d40cf06703241840bf05982b0152093048023010c07b03d01e40ee075038019c08a04201e00e8056028 else (if page<2 then 0x42ca15909e84c412a05501e8043fd1f7cf7677f3b21d80e967023801bfcdf26c634d9a64d3069634a1a48d2268e3439a00cfc63130a17c4b8c5c52d89604a64519283932c96446822d116089e4402180ff87fa3fc1f98fc47cc3da1ec0eac6e635017e0bb85d02d9 else 0x5ac2d5d6a8b4a5a3acad64eb1e5852b35598ac5561aaf1576aba55a2aa154eaa554d2a014b0a34504a71538899a4cc26253109804b3a5992c89634afa541294949493a48523690e47f23dd1e68f2474a3991ca8d2468a3351988c6460a2f516488c43fa1e10ce85e)) else (if page<4 then 0x7713aadd3ee9273eb835c18e0a6fe3785b9adcb6e4b715b72db46d63655b24d706a3b4b1a44ce2668b31d982cc065e327992ec8a63e31ed8f2c75639b1bd88cc4361bb0d981cbf35f4af957babc95e42f1d78cbc45e1aedd76cbb55d22e656f4b775b82d8d6b4b59 else (if page<5 then 0x91e48ce4292128edc7663ad1d58e6c7263751a08c6c5ce2cd1648b145862c11518a6c4ca26112f89644ae255127893445a21d0fe872c37618b0bc856428611f08283fc1da0b505682a40f205d021807bff1fcafc67d7beadf3cf817b63d55e6af2278dbc55e18efa else 0x139a9ccce626ef3709b64dae6d53699b3cd926c73619afcd7a6bb35b9a84d3a69933d99a4cce65f32b991cc56627312988cc4261f30596ecb6e5632a9952ca924f927b93d49d64d326193049764b925b))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 45, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4977 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 365) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4977 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4977) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg365 : ∀ k : Fin 4, 4977 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 5019 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (365+k.val)-4977) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 369) : 4977 ≤ seedRef (i) ∧ seedRef (i) < 5019 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4977) := by
  have h := origin1Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4977 ≤ i) (hi : i < 5019) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4977) := by
  simpa only [show 4977+(i-4977)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4977) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5019, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs365 : i < 365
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2]
  by_cases h : i<5019
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5019 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5019) hj
    change Sat f (wantedMask (i-5019))
    rw [q]
    exact outGood f good _ hj
