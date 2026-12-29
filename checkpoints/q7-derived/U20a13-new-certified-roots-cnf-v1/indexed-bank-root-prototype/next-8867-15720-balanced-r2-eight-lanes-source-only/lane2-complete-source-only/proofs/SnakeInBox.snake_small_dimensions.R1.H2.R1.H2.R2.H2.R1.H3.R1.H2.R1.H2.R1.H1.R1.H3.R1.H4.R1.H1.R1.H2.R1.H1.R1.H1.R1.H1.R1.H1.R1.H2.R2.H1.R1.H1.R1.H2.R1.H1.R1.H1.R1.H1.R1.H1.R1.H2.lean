import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xcbb0248114004, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0x6d4b5920e607201a00b40580280124010005, 0x1ac907581e40d005a0280124010005, 0x34012005, 0x148044012005, 0x2480a4012005, 0x4401a005, 0x9401a005, 0x11401a005, 0x13401a005, 0x4400a00410148080022005, 0x26005, 0xd402a005, 0x15402a005, 0x3280a404a005, 0x37ae04d02480d4052005, 0xa401a00b00500268124052005, 0x6c8c1d608003f81e40e807102680e006a005, 0x26812408a005, 0x2a812408a005, 0x32812408a005, 0x32813408a005, 0xa603300e206502e014009a005, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x4400a0030010004401c008, 0xa4019c0a004f0248110052008, 0x5200d00500248118088008, 0x5200e20670278124088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5480c4052009, 0x1b2312703ac1820b0050026412208704081e408000c, 0x1acad4e853019806c02e014008800c, 0x4200d, 0x7a00d, 0xba00d, 0x11a00d, 0x27807c02200f, 0x65e03300d805a82a41400990490228024010, 0x32f19490490240024010, 0x19760490240024010, 0xeb0708284030010, 0xcbb0240114010, 0x104042011, 0x3880c4052011, 0x28813c09a011, 0x1b23d3704041fa0eb070814009e011, 0x30814409e011, 0xcbb6524124012, 0x6c93592013, 0x42015, 0xba015, 0xcdd65dc130018, 0x2c8154092019, 0x66e013c01e, 0x3f810407e01f, 0xa0030010004101e00e0060020, 0x608204082021, 0x19b804f0240114021, 0x6f5c0e806c0340194088024, 0x4b2028, 0x364617007e03c01d60800280134060029, 0x388104062029, 0xb802000e206e0340134082029, 0xb801f40e206c0338140082029, 0x348194092029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x13806601520a004c825810e029, 0x35959e707580e805c02c, 0x3881b40ca02d, 0x1bc07e02f, 0xa0030010004101f00f0070030, 0xb801f40e206e0340134082030, 0xb802000f2071033814009e030, 0x5c00e206e03601a00a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x1b2307582000fe07d03881a00a0030, 0x162031, 0xcf383ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x6c8c2020eb07083041000790340170070035, 0x1bd7cbb08741240900450194092035, 0xbe03f010007d03881940b8035, 0x3e81d40ca035, 0x6eac3f80eb07081e40ea035, 0x4ce036, 0x1b2307582000fa07903401600ae038, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0x60810407e039, 0x172039, 0x3f810407e03b, 0x359217c07e02000fe06c02e01640ac03c, 0x15509c008203d, 0xbf03f810007f03b01b80bc03e, 0x17e03f, 0xe004001820b50548280122040, 0xe004001820bc05c02c0140040, 0xe004001820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x1ac912c03e01d60d005802040e0041, 0x4081e40e2041, 0x4081fc0e2041, 0x35921fc07582040e2041, 0x6082e4162041, 0x6082f4172041, 0x9c0182041, 0x1b40ca045, 0x33813c092047, 0x1640ae047, 0x34de0eb07083440e0048, 0xd6569bc190048, 0x192049, 0x1fd07583701b00d406683281900b8050026411004c, 0xe603b01b80d0066832811804c, 0x6a743980eb070834012204c, 0x7301d80d0066832818804c, 0xd656a7419804c, 0x30814409e04d, 0xeb068817409e04d, 0x1ac902e81640ac04d, 0x3881b40ca04d, 0x3e81c40da04d, 0x96419a04d, 0xd4e87381fe0eb070824410e04e, 0xd656a7419c04e, 0x3881bc0ce04f, 0x5c010007103701b00d0050, 0x1a2051, 0xd6481680ac054, 0x1ac906b03500ac054, 0x1d40b2055, 0xb6055, 0x1f40ba055, 0x3e81e40ea055, 0x1aa055, 0x1ac903c81840b4059, 0x1b2059, 0x1f40ba05b, 0x1b605b, 0x17e07f01fc0fa07603a81b80da05e, 0xbf03f810007f03d01d80dc05e, 0x6eaf53a0eb07083601a20cf06082800da060, 0x1b2307583a01c20dc06c035815209904381f00f0060, 0x2000f107583841b00d0058024410e060, 0x1d60e106f03701b00d0067828010e060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0xf004001c20de06e0340140060, 0xf004001c20de06e0360140060, 0x522060, 0xa401c2061, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x3e81e40ea065, 0x3f81c40de067, 0x3f81e40ee067, 0x1d2069, 0x4081f40e206d, 0x7e81f40f606d, 0x6dfb53a0e1068833c0fa06d, 0x4081fc0e206f, 0xd9184001d60e106802c00f8070, 0xd9183c01d6070, 0x4081fc0fa071, 0x1e2071, 0x1ea075, 0xd9183e01d6078, 0x6b241f0078, 0x4081fc0fa079, 0xfe03f41f40f4076037017807c, 0xfe04001fa0fa076037017807c, 0x6eac3f8100075838418207c, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01b807c, 0x6eac1f807c, 0xab01fa07d, 0x6eac3fc100075837817c07e, 0x6eac1fc07e, 0x202081, 0x10e8248114086, 0x6520114086, 0x1560aa84400d805c02c01520a004c8244110087, 0x548264112087, 0x6482a4112087, 0x25c11e087, 0x126087, 0x6601b00b80500264128087, 0x4f826412e087, 0x6b826412e087, 0x270132026412e087, 0x31c12e087, 0x13809643300d80548280132087, 0x6601f20d805a8280132087, 0x39c0eb06f034019e087, 0x6401a00a00488238118088, 0x6601b00a004c8258128088, 0x6601b00b80500264128088, 0x2ac15506601b00a9050026412c088, 0x6601b00b50548280132088, 0x7201b00d00648318188088, 0x7201d00d8068032418c088, 0x6482a4132089, 0xf883601a00b004c824812208a, 0x7041b00b8050026412808a, 0x1d608b, 0x4420dc06d02f01740a004f025012408c, 0x8841b80bc050026812808c, 0x8b41b80bc050026812808c, 0x22106602b012008d, 0x6c8c1f00eb0600278132090, 0x6082c4152091, 0x708344192091, 0x70834419a091, 0x70834419e091, 0x43a0da05d0278136092, 0x4420da05d0278136092, 0x1ae093, 0x6c93592093, 0x2d4132095, 0x354132095, 0x384142099, 0x6082e4152099, 0x7c82e4152099, 0x27012702e4152099, 0x6082e416a099, 0x708364192099, 0xf004001c20de06e03601a0099, 0x1ac907083681b2099, 0x7c83841b2099, 0x8741f40de06e036c19409a, 0x8c01f40de06e036c19409a, 0x36c13e09b, 0x17a09b, 0x7f830417e09f, 0x70837c1ae09f, 0x7f83841be09f, 0x3841820a1, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x7c83a41920a9, 0x1d60ad, 0x7c02000f107703b01a00b0, 0x4ca0b4, 0x30417a0b5, 0x7e02000f907b03a01b00b8, 0x1d60bb, 0x1560aa81fa0bd, 0x4e20c0, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x1c407203501900c5, 0x6a83341920c5, 0x70834419a0c9, 0x70834419e0c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x70834419e0cd, 0x7883841a20cd, 0x3841ba0cd, 0x1ac9070837c1a80cf, 0x70837c1ae0cf, 0x7f83841be0cf, 0x7083741b20d1, 0x70837c1b20d1, 0x8083841b20d1, 0x8083c41c20d1, 0xd6483681ac0d4, 0x1b60d5, 0x37c1b20d7, 0x7f83e41ee0d7, 0x8083841be0d9, 0x3841ba0db, 0x7f83841be0db, 0x3f41c20dd, 0x8083f41f20e1, 0x8083fc1f20e1, 0x8083fc1fa0e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x462191, 0x438199, 0x440199, 0x44a199, 0x45a199, 0x462199, 0x4401c1, 0x4481c1, 0x4581c1, 0x4421c5, 0x44a1c5, 0x44a1c9, 0x4381cd, 0x4421cd, 0x4481cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4481cf, 0x4381e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x44a1e9, 0x4401f1, 0x4581f1, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4581fd, 0x43a1ff, 0x15509c04c824e, 0x4b224f, 0x522259, 0x556259, 0x55a259, 0x1560aa84e0264, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3591a9d, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x2aa12701e4072029, 0x155093838010006082c0132040, 0xaa849c17808003041600a904c822010007d03c81a0080038, 0x6c8f5920eb070836413208003e81e40d0038, 0xd91eb273cc0f8075838413c0990480200022005, 0x6b243901c407203841ba0d80680324110087, 0x1ac90e706601d60e106f83601a00cf0500264110087, 0x1ac911286602000f907583841a00c90608264110087, 0x35922250cc04001d60e106a03401920c104c8254110087]
def ts : List Step := [⟨0x1ac911286602000eb07083501a00c90608264110087,46,0x45808f00ba0178048809b0294053407d806d015601c4057006c012803dc05300c7022a034807e00f8018c032007500e700c20334067016c0242048809180f60260058c0b0815f029605a409f013d01d60480058816b⟩, ⟨0xd64889433010007583841a00c90608264110087,38,0x6b80da01a8053007d807200e201b008300f7018e034406900fc0190031407500e7019a0338072811602da05ac0b4814b027c04f407d00ff01ac04800908122024603d806180eb⟩, ⟨0x35939e607c03ac1c209e04c824010e080,8,0x5805680b4015c01860038000015f⟩, ⟨0x6b2444a10007583841a00c90608264110087,2,0xb70136⟩, ⟨0x6eac2000eb070836c1b00d004c810407e01f,9,0x153028e02e8076011b017600ec033011a⟩, ⟨0x3593a9dcbb07301d60e106801840a204f,7,0xb003e003300fe00d40718127⟩, ⟨0xd6487381d60e106a034019e087,2,0x8700cb⟩, ⟨0x37ae2aa12704001fc0e106c034018207f03e81e40ec06e03681a00c005e,29,0x9b0294043409d810a00d2017007e805601f801540aa004000d804a80b2006000c202a002f8066012c02540328130026403d804f80b2⟩, ⟨0xd6481f40ba056,3,0x2280470093⟩, ⟨0xe403601a00c90630310152087,2,0x6880c1⟩, ⟨0x353b9b812c84402000f107583841be0d706802c009a005,25,0x1a0062001c014802e007c0264043003a0140043c07a0160022e02f801a015a006a057809380e201ac0558020000c⟩, ⟨0x8841d60d4068033419004c,7,0x1f40828140027804800910109⟩, ⟨0x9643300e106c026412c087,6,0x6780c001cc03e00ab8158⟩, ⟨0x353ba6fcbb03ac1c20d102400a404001f,21,0x1c0052001c0180086005c042006e807800ee0580044812b02c605840af800101c6057809380d6⟩, ⟨0x6a772ee25907583841a20550278124020005,61,0xb40200047403d00b80180028805f00e8015800ac0168038007e043408600de0072023004900b000fc0010002800c008a000c00880a1003a004000b0090011a0358090012102440424094812402c00588094015b02ba0498044803501c6049c096816302c2057c0af00f802b001e40040040⟩, ⟨0x1ac915604001d60dc06d036019a0c805c028013c09904602200f804c,17,0xd901ca038003d0152029e040005b00b801fe0424094812401c6049c0b0815f⟩, ⟨0x35939e712c84001f20eb06e03681b00cd064028013c099046021c0e20680328130088024,26,0x6c00e101fa04d408080e40194056402a005500b400fc051017c01d003fc094812401c6049c0b1816102be056006000f8⟩, ⟨0x35939e712c84001d60dc06d036019a0c80500278132090046021c0e20680328130088024,14,0x1f80a3014405f007380db016205f40b1816102be056006000f8⟩, ⟨0xdeb81f40f20710340194088024,3,0xfc05100a3⟩, ⟨0x1ac907583841b00cf066828013208c044021c0c004c,11,0x5a809b0145028204fc04d007b02160488084810d⟩, ⟨0x35922590cc03841b40d805c0280132087,5,0x11501ca03180620179⟩, ⟨0x353a0eb0708218098010,16,0xf8037809f802b017a02f806b015b02ba049801a80e302bc01f80b00127⟩, ⟨0xd64896433019008083e01d60e106c034013c099046021c0b8010,28,0xa805bc02b80cc02020308064802a02f203580ad815d024c00d4071812701cc030007c016402aa04a40920047016201000af80bc⟩, ⟨0x6b2439a10107583841b80d904c81e40d0038,21,0xb301e402bc05c00ef00bc04640b380ed0124048809201090260058c0b0815f027e05480a180bc⟩, ⟨0x35922590e684041f00eb07083701a0099046021c0b8010,16,0x18a060c0bc8184026c0504099814402c805540948124008e02c4020015f⟩, ⟨0x1ac912c87341f00eb070834019a099046021c0b8010,26,0x5d80b20236059c076809d016c026c0c2804702c802c4094812402c2057c0aa804001400558073010d02a4050c0a48142⟩, ⟨0xd6489641d60e1068033413208c0438170098010,18,0x808102019202700770186029204d80a1014100f6048808480f801400558073010d⟩, ⟨0x1b23cf384041f20eb07081c40a0029,16,0x84014805c006a01760474081011e017803e80b0012702c201180b10128⟩, ⟨0x35939e712c83e41d60e106d0334190099046021c0e206502e01640ac0500260110078024,31,0x2b403180bb014402e407a809e016c05f40c4014802a004d809a818101d004c40b1816101f00560050015601cc04340230162025001000af8092⟩, ⟨0xd64e79c4b210007583841b40d80668320132090046021c0f80710328130088024,14,0xbc8136018a05440bf00b602c20398086804602c404a0020015f⟩, ⟨0x6a744b20eb070826401a005,63,0x10801e006a020602f00c500b802fe059005881890128022803b00a1012400780bd801f004001e0092815c008c056804300ac005c041c085810c01bc02240c3818200fc00280058006001800240140027004c009407d00d602400484094812402c0049c0b10128025804b40b1816102be05780aa8040⟩, ⟨0x36479e7075830010007f0388140070029,27,0x12802480a100c4012c052004c00a00144032004200d403e80900121025204900b00127025804bc0b18161008c05880940101⟩, ⟨0x1a9d12c84041fa0eb0708344132005,58,0x3c0032010c0160016010702160378050807e014a005002f805b02a004d009a80c9017c00d00ad015c031801540aa016401760404058811f0206047406b0120024204a40920160006a038c093813002c6058407c015501cc022405e0113008c02b008a0162025001000af815e⟩, ⟨0x353b97612c83f01d60e106882000e2065,32,0x1000164043007e00aa037c06f0154005c01b0018004200a0028806b012902480580093812f0262058c0aa8089008c05880940040017005840af815e⟩, ⟨0xd4ee5d839c0fc07803ac1c2080033814009a029,25,0x85017600b804380a4006002200208083025e058c02300ac02c404a005c016102be02f801a003501c6057809380d6⟩, ⟨0x1acad4ee5d81c20d10668248100071034019c052012,13,0x51010e00c0043002c02160378097816302c2057c0af0089⟩, ⟨0x6a772ec25907e03c01d60e106c0344132080,34,0x64813600d80518022018f010601f80c800a1031c02f801a00d6024004840b0003501c6049c097816301f003980448046015805880940040017005840af815e⟩, ⟨0xdd5e79c2020eb07081f40e206c034019c0a0029,12,0x1760410052006a0110011007d0160024e04bc0b180bc⟩, ⟨0x353b9e712c84041d60e106881f40ce005,41,0x5500ae0550049806a00d80014011004200f00138083808600fc02a4041819201f40580093812f02c6058407c00bc008c0588094012502c802c40c400ac022802240af815e02aa01000948124⟩, ⟨0xd4e89642020eb0708344132005,34,0x83807e00f0006000b817f002202840c980b1031004940ae015a032202e00c680460158045008980bc024004840b0012702c404a00b1816102be05780200089⟩, ⟨0x6b273ce25908003ac1c20d106682641000710340194018005,43,0x54005b0135014400a8028000d008401b00ac805400aa024800780360040000c00b800800f0041c06b0129024805800ad815d024c00d40718127025604b4097816302c2057c07c0158008003980448125⟩, ⟨0x6b2b53a25906602000e20680328140018005,17,0x2004400dc02800190030020803f012e025e058c0b0815f02bc03e00088040⟩, ⟨0x6a744b20eb070834413208003881a00ca005,28,0x400d803a001b00a0001c018002c02b405700ca80de032c058001a80e3024e04ac097816302c2057c0af018b011206500088040⟩, ⟨0x6b2737025908003ac1c20d106682641020710340194018005,49,0xf300d202ec09d80fd015404dc07e006b009e0120074815400f001d0062806c0006000801f002f006c006c00380300058041c06f012902480580095812f02c605840af80f802aa03980448011008002f801a015a006a038c09380d6⟩, ⟨0x6a7737025907583841a209903881a00ca005,26,0x1700df000e02180010080006e006400c007e0330056806b0160024e04b80b1816102be05780c58089032800440200197⟩, ⟨0x6a774de0eb070834419807103280a4018005,19,0x1e00840008010c000804000370032006003f0160024e04b80b1816102be05780448011⟩, ⟨0x353a25907583841a209903881a00ca005,45,0x13600540544006807000d8056402a0055001e00d804900030040005c0040078020e0668092815c0332065c06b0129024805800ad815d024c00d40718127025604b40b1816102be057807c0158008003980c58089⟩, ⟨0xd6489641d60e106c033419009904382040e2041,16,0x22c060403d013601d00544058007000dc04240af80e60108043406000f8⟩, ⟨0xd64e79c4b210007583841b00cd064026410e08103881b80d0050,29,0x4f014e014c05b00680276054007e8137026a03f006480e902a801a8036019c01f404a40920160024e04bc0b1816102be03e00aa80e6⟩, ⟨0x6a773ce25908003ac1c20d8066832013208103881b80d0050,18,0x53804f016c00c00a78182017a067406b00e3024e04bc0b1816102be05780200084⟩, ⟨0x6a773ce25907583841a20cd04c81c40d0005,46,0x9b013a019206080b2806a00d800c0021005300a20678049002100ea00200438078010c041c085808401f404a40920160024e04b4097816302c203e00aa804001cc02240ca00a1033604800af815e02c404a00908125⟩, ⟨0x1a9d12c83ac1c20d106602800e20680338124018005,31,0x25c0120101010202180ac8076003e024802a801e002a004c009000802520490096812e02c605840af815e02b001000500156011201f80b00127⟩, ⟨0xd6489c44b2100075838419209903881b80d004d,33,0x118013003f80a700bd01f2047005d8151029e02c005c006f00e001b802680e700860108080806c01ac038c093812f02c605840af80f8008002800ab00eb⟩, ⟨0x6eac4e024e0fe07002000eb070830413207103701a00a004d,10,0x2780530106059405a8073025204900978163⟩, ⟨0x353b9e712c83ac1c20d104c81c40d0005,47,0x1c0021806a0344054009a80d501a0039007e00e902a80684043808601a604200758078034001f80cf812501f40358094812402c0049c097816302c203e00aa804001cc062c04481940142066c090015f02bc05880940121⟩, ⟨0x1a9dcbb09642000eb070834419209903881a00ce04d,37,0x1500168040008e01350170032404181a1009e021c0180086005c042007580dd024404a40920160025e058c0b0815f01f0056002000e6011202f801a003501c6057809380d6⟩, ⟨0x6b274dc27012c84001d60e106c026410e07103701a00a004d,17,0x70008601ac0d1013b02a004dc09a80c9025e058c0b0815f01f0055402000e6⟩, ⟨0x6b274dd97612c84001d60e106c02640e206e034014009a005,32,0x1b802fc0160150001a02d4073803d009a010c021010100d806940948124025604bc0b1816102be056002000e6018002f801a003501c6049c06b00f8⟩, ⟨0x6a744b20eb07083601a20cc04c81c40d0005,51,0x54c09a00ba019203cc035806c007c00bc00d8007006000b806f8110010c02ec04380a4034c04ac0b1816101f0010004480be006800d407180d600f0069003f015a02b8068c0ca0160024e0680050819b0240057c0af0162025004840c580e6⟩, ⟨0x66e04b211007583781b80db05002641200870388140018005,18,0x9c00f0009003c4062806c007c00bc00d8007006000b806b0124021203e0020015a⟩, ⟨0x6c8f4dc25908003ac1b80b5050026412208703c81a008000c,19,0x2dc0a80166004604e406e006700d60488098016302c2030007c016402aa01000948124⟩, ⟨0xb801e40e206e0340134082029,2,0x370043⟩, ⟨0x353a25907583841a20cc04c81c40d0005,49,0xfc02a806a403601aa010e021806f81a8016203b8089011101da069c03c01a4034001f8094812402c004ac097816302c2055402000e6031602240ca00a1033604800af81620250048405f003402b405700d1803501c6057809380d6⟩, ⟨0x1a9d12c83ac1c20d104c81c40d0005,48,0x26c01200a880c500d802d801f002f014e006c0278087000e00c0043002e0320042c06f01ab017c00d00ad015c034602840cd80d6024004840b00162025000d40718127025604bc0b1816102be057807c004001cc062c0448194⟩]
def os : List (Nat × Nat) := [(365,0x1ac911286602000eb07083501a00c90608264110087), (366,0xd64889433010007583841a00c90608264110087), (367,0x35939e607c03ac1c209e04c824010e080), (368,0x6b2444a10007583841a00c90608264110087), (369,0x6eac2000eb070836c1b00d004c810407e01f), (370,0x3593a9dcbb07301d60e106801840a204f), (371,0xd6487381d60e106a034019e087), (372,0x37ae2aa12704001fc0e106c034018207f03e81e40ec06e03681a00c005e), (373,0xd6481f40ba056), (374,0xe403601a00c90630310152087), (375,0x353b9b812c84402000f107583841be0d706802c009a005), (376,0x8841d60d4068033419004c), (377,0x9643300e106c026412c087), (378,0x353ba6fcbb03ac1c20d102400a404001f), (379,0x6a772ee25907583841a20550278124020005), (380,0x1ac915604001d60dc06d036019a0c805c028013c09904602200f804c), (381,0x35939e712c84001f20eb06e03681b00cd064028013c099046021c0e20680328130088024), (382,0x35939e712c84001d60dc06d036019a0c80500278132090046021c0e20680328130088024), (383,0xdeb81f40f20710340194088024), (384,0x1ac907583841b00cf066828013208c044021c0c004c), (385,0x35922590cc03841b40d805c0280132087), (386,0x353a0eb0708218098010), (387,0xd64896433019008083e01d60e106c034013c099046021c0b8010), (388,0x6b2439a10107583841b80d904c81e40d0038), (389,0x35922590e684041f00eb07083701a0099046021c0b8010), (390,0x1ac912c87341f00eb070834019a099046021c0b8010), (391,0xd6489641d60e1068033413208c0438170098010), (392,0x1b23cf384041f20eb07081c40a0029), (393,0x35939e712c83e41d60e106d0334190099046021c0e206502e01640ac0500260110078024), (394,0xd64e79c4b210007583841b40d80668320132090046021c0f80710328130088024), (395,0x6a744b20eb070826401a005), (396,0x36479e7075830010007f0388140070029), (397,0x1a9d12c84041fa0eb0708344132005), (398,0x353b97612c83f01d60e106882000e2065), (399,0xd4ee5d839c0fc07803ac1c2080033814009a029), (400,0x1acad4ee5d81c20d10668248100071034019c052012), (401,0x6a772ec25907e03c01d60e106c0344132080), (402,0xdd5e79c2020eb07081f40e206c034019c0a0029), (403,0x353b9e712c84041d60e106881f40ce005), (404,0xd4e89642020eb0708344132005), (405,0x6b273ce25908003ac1c20d106682641000710340194018005), (406,0x6b2b53a25906602000e20680328140018005), (407,0x6a744b20eb070834413208003881a00ca005), (408,0x6b2737025908003ac1c20d106682641020710340194018005), (409,0x6a7737025907583841a209903881a00ca005), (410,0x6a774de0eb070834419807103280a4018005), (411,0x353a25907583841a209903881a00ca005), (412,0xd6489641d60e106c033419009904382040e2041), (413,0xd64e79c4b210007583841b00cd064026410e08103881b80d0050), (414,0x6a773ce25908003ac1c20d8066832013208103881b80d0050), (415,0x6a773ce25907583841a20cd04c81c40d0005), (416,0x1a9d12c83ac1c20d106602800e20680338124018005), (417,0xd6489c44b2100075838419209903881b80d004d), (418,0x6eac4e024e0fe07002000eb070830413207103701a00a004d), (419,0x353b9e712c83ac1c20d104c81c40d0005), (420,0x1a9dcbb09642000eb070834419209903881a00ce04d), (421,0x6b274dc27012c84001d60e106c026410e07103701a00a004d), (422,0x6b274dd97612c84001d60e106c02640e206e034014009a005), (423,0x6a744b20eb07083601a20cc04c81c40d0005), (424,0x66e04b211007583781b80db05002641200870388140018005), (425,0x6c8f4dc25908003ac1b80b5050026412208703c81a008000c), (426,0xb801e40e206e0340134082029), (427,0x353a25907583841a20cc04c81c40d0005), (428,0x1a9d12c83ac1c20d104c81c40d0005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 365 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x26e932896c462218102475a3901970c805f42ee16a8b505a22c215e0ac454029d14e0a6c4e825512a092848a23611687543461a00cf066c33216a0b4057c1fe0f507983c81e20ed06f036c19c0ad055027812207b03d01e00ee06702f81740b805901d80e0054029 else (if page<2 then 0x463a30d17c8b7456a2910e484d423a0e905e8264032000ff87e73f29f8cfc47d63e79f30f927c33de1e9cf2277c3b39d2ce7c72b3921c7ce366ef35f1ae0d666ae3491a40d1868432998b0c5662a3149894c3e6183039798b6e5a12cf9674b2058e2c695e4ae656c else 0x5ceae19700b785af2d51690b32596ac9964ab2058f2bc95dcaec571ab1958aabb558aa9d548aa254e29d94d0a6452c2955486a3950da83d41aa08503a7b53d49d44e6a6f537899f4c9a6212ea95c4ada5592a49514a2a4fd27291448623fd1f68f246e23691a88c9)) else (if page<4 then 0x799bc55de4eec763ba95d0ae66732b859c12e056ff3785bb6dd56e83719b86dbe6ddb6b5b56daa6d4b699ac2d5f6a2b4f5a50d27690b47da36d0f673b265916c8864331f58cec6362530c5858c2760f3065830c066012fb57d8be55f02f7d7babd75ea2ef1758ba9 else (if page<5 then 0x90147e23d91eb8f4479a3cb1a78d346923471a28cdc60e2f916e8adc48a229101856c26212907983b41ca0e306e83641ae0bb055822c11208702d812c08a02f0138053ffdfecfee7f53fa5fd0fe17eebf71fa2fcd7e53f25f82fa17cfbdc5edcf607afbd79eb8f49 else 0x12f3976cbaa5c92cc9644b0e57f2bd95bcace5612ab9554a9a52f29594a4a4e4f727893bc9da4d926a92e496a4b125792b49324792399144892447222910482a4112079034816409203))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4792 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4792 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4792 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4792 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4792 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 36, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4792 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 356) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg356 : ∀ k : Fin 9, 4792 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 4852 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (356+k.val)-4792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 365) : 4792 ≤ seedRef (i) ∧ seedRef (i) < 4852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4792) := by
  have h := origin1Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4792 ≤ i) (hi : i < 4852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-4792) := by
  simpa only [show 4792+(i-4792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-4792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4852, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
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
theorem osLen : os.length = 64 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<64) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<64) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2]
  by_cases h : i<4852
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4852 < 64 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4852) hj
    change Sat f (wantedMask (i-4852))
    rw [q]
    exact outGood f good _ hj
