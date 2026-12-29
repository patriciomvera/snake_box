import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x1b94d37036807402200e002800c004, 0xdca69b800c004, 0x6702d80a404e004, 0x6f5c0aa04901a80b4010005, 0x2a805b02a8124032005, 0x1a80a404a005, 0xaa01e40b805802a814806a005, 0xaa01e40ca05c02c01540a4005, 0x1b806402e007, 0x3380a404e007, 0x11c04e007, 0x4a015006803380e0052007, 0x5200ca05702a8124052007, 0x3485a1309403e41720a80340194052007, 0x27812408e007, 0x8c02600b0038010006402c008, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0x9402a00f206801a80b4052008, 0x54028c0d005b01c00c005a008, 0x54028c0e205b01c00c005a008, 0x5200e206802c0124088008, 0x5200d0058028012408c008, 0x342d9bc09402a013008603c81940b6008, 0x198e0248048014009, 0x16c052009, 0xb600b, 0xa703380dc05e028013c09400e, 0x13c05e00f, 0xb6013, 0x5500b805802a8148088014, 0x3a815406a015, 0x12a015, 0x4c02180b6018, 0x492018, 0x104042019, 0x9402a00d006501a80c0052019, 0x3c80e4052019, 0x5580f205e02b814806e019, 0x5500e805c02a8148088019, 0x6c826412a019, 0x1a6c01d008803c01c, 0xcdd021803c01c, 0x337998d04f027003c01c, 0xcde663c03c01c, 0xb601d, 0xb601f, 0x146023, 0x1a80b4052025, 0x1c80d4052025, 0x3280d4052025, 0x2a00b6028, 0xcf466ec2000f107603401920b0054828c0e0028, 0xd403a01600a90530290110028, 0x4b2028, 0xc405a029, 0x960062029, 0x2080e406a029, 0x3c80e406a029, 0x3c8104072029, 0x25c03c8180072029, 0x36cc0a303501a4092029, 0x2c4092029, 0x6d981d40a303c81a80d2029, 0x960152029, 0xd603b01600ad055029011802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x1c406202d, 0xd0a679c15c02e, 0x2d00b6034, 0xda02f01700b50590290128034, 0xda03d01700b50590290128034, 0x1a40d0986d01e80b805902b4128034, 0x4ca034, 0x3c81d40aa035, 0xd20684c16c036, 0x172039, 0x34dda3f06002e808003a, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0xd3703000b6040, 0x4001d80da06082f01740b8056828c118040, 0x5500e805c02c01540a4044, 0x328154092045, 0x18a045, 0x6b2353614e06701b80b6046, 0x2b813c092047, 0x18e047, 0x1a9cd3683200b6048, 0x14409e049, 0x1c40a2049, 0xd6e8358146079033816c0b0049, 0x6d981d40a303c81a80d2049, 0x3940ea06d033819604a, 0xb604b, 0xe603b01b80d0066831011804c, 0xe603c41a00cd065031015a04c, 0x3981c407883901c20cd065032015a04c, 0x96419a04d, 0xa8419a04d, 0xd646a6c19c04e, 0xb6053, 0xd7a6b1c1a8054, 0xd7a6b741ac056, 0xba05b, 0xbe05b, 0x6e4f37998d0f004001c20d806803340c005b, 0xd605b, 0x1b930f804001e20e806783340e005b, 0x37262580f804001ee0f107403400e005b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6838414205b, 0x1b605b, 0x1b9308083c41c205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x6d981d40e607203800d4060, 0x1c908003c81d40e106d03601a00cd05d028c140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0340140060, 0x4c825c05c82d4152060, 0x26412e0920180060, 0x36cc0ea05181a80cc064, 0x1de06f, 0x8003c41d80e806802e01600a90530290110070, 0xf804001e20ec074038415a070, 0x8c01e40f107703a81d00e106d02e8160070, 0xf804001e20ec0740340160070, 0x542070, 0xa801e2071, 0x1ea075, 0x1b9307c01f80f8078, 0x1f2079, 0xde06e4c1f807c, 0x6f041fc07e, 0x146087, 0x8b41a00b00500238118088, 0x6a01d00b805802a4146088, 0xd403a01700b00548298148088, 0x12c06a01d00b805802a4148088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0xd603b01780b005682a814808c, 0x33415a08d, 0x33c13e08f, 0x6f833c19608f, 0x77833c19608f, 0x19406a0270130095, 0x492098, 0x5c82d4152099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x70837419a09d, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6b741760a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x6d81ec0be05c02dc1640a6, 0x4b20a8, 0x3c41620a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x6082e416e0a9, 0x4ba0ac, 0x6082f416a0ad, 0x7883b419a0ad, 0x7f83c41de0af, 0xf804001e20ee07603a01a00b0, 0x15007c02000f107703a01c20b0, 0xa801e20b1, 0x4ca0b4, 0x12e03e41720b5, 0x7e02000f907a03a01b00b8, 0x8b01fc0fc07903a81b40ba, 0x3f41ea0bd, 0x3fc1de0bf, 0x1c407203501900c5, 0x6a83341920c5, 0x6e835419a0c5, 0x7083641aa0c9, 0x7083641ae0c9, 0x7c83841b20c9, 0x3c41a20cd, 0x7083741aa0cd, 0x7e83c41da0cd, 0x3e80fc07c03d41c80d4, 0x7083641ae0d5, 0x70837c1b20d7, 0x7e02000f907b03d01d00d8, 0x3fc1ee0ef, 0x37ae119, 0x37ae149, 0x37ae14f, 0x37ae155, 0x37ae157, 0x442195, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4581ad, 0x4421b5, 0x43a1b7, 0x4421c5, 0x45a1c9, 0x4421cb, 0x45a1cb, 0x4421cd, 0x45a1cd, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4421f5, 0x4581f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x3729a6f, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0xdc983e00f005b, 0xdc9e6f331a1e007883a81cc0e406c03340c005b, 0x12407c42000e806082e014605b, 0x3841b20d6064828c0b6046, 0xf1074033014605b, 0x4001e40f107503a01c20da06c035419a0c905d0280110070, 0x1c907883341920b005181c40b6038, 0xf1074028c0c205b]
def ts : List Step := [⟨0x3e41e20e8064828c0b6058,60,0x2c006c039003a008c00d405900c0016c014002480d101820084046002000ae01ac063005901e203b804b80eb01d401fc08180ca00da01a805680af00ec0358054807801ec03e007d00530150040007f007b00a803f403e80cb020c01dc057007900fc04240550070015602b003e00b0⟩, ⟨0x9601e20e8064828c0b602c,36,0x1d6040c07000a00086027804c80ba01e40114022004600f4029005300ae016003d807c00fa00a602a008000fe00f6015007e807d020c01f808480aa00e002ac056007c⟩, ⟨0x1500a3038816c07002d,4,0x36005801a8047⟩, ⟨0x7883a01920b905181e40e205b,65,0x4e009200a405a0059009e0258014005c00d601b0011810501900324050006f01d60374084003701660108086005000dc01b403500f700f4024405200a5015c02bc03b00d601ae02a403c00f601f003e802980a8020003f803d805401fa01f4065810600f201f808480aa00e002ac056007c0160042c07a808b⟩, ⟨0x2a10d484001d00d006683241700a303c81800b6058,54,0x260022009c0230010002900b202e004b00f300b801ac011809e020a032006480a000de03ac07200e101ba0368036806a01ee01e804880a7015c02bc058007601ac02a403c00f601f003e802980a8020003f803d805401fa01f403f00aa00e002ac056007c⟩, ⟨0x12c06a01e20e805c02a4148088,2,0x4a80b3⟩, ⟨0x3c41d00c905181c40b6058,44,0x172015804c80ba009202e0028803c007c00f40860035021e0438086810b01ea022c02a007801fa01f407c80f700f4029003b00a8020003f803d80cb020c01e403f0109015401c005580ac00f8040808500b0⟩, ⟨0x15003c41d00c9054028c0f205b,44,0x17201580288049007a014004c80ba0028005405c003a0082006c08580f4006a02c803c00f901ee01e8054010001fc01ec029009100e803f403e807300a801d4083007900fc04240550070015602b003e00b0⟩, ⟨0x33d19bb12c04001e20cd06482a4146070,8,0x17400d805c004201e8032c05f008a⟩, ⟨0x7883b01d00c905181e40e005b,62,0x270049005202d002c804f012c00a002e006b00d8008c08280c80192028003780eb01c803bc044808600dc01b403500f700f4024405200a5015c02bc03b00d601ae02a403c00f601f003e802980a8020003f803d805401fa01f4065810600f201f808480aa00e002ac056007c016002f8088808a⟩, ⟨0xe106c832414607902d816006a027,18,0x8006001401ac08280c8019201b403500fd00fa02bc06b00a900f0040007f007b⟩, ⟨0x3c41d00c9051816c0b0035,65,0x4e00ae01ac02c8107012e01fc08a0010006401b403500ad015e01d8029007400e601d406b00a900f0032c03b80ae0036010401f00b80072011005d011300f400e0089011101140408085011000f201f808480aa00e002ac056007c0160041807c00fa00a602a008000fe00f6015007e807d00580244018002f⟩, ⟨0x1e20e8064828c0b6058,72,0x50013c03600230162032405000d2018801bc04400eb01c4037806e80d901280208024804d022a024004780b8019a02e80898111017c02280880102021401d0037006a00ea03dc03d00910148029405380ad015c02bc03b00d7015201e007b00f801f4014c054010001fc01ec02a00fd00fa032c083007900fc04240550070015602b003e00b0⟩, ⟨0xd483c41d00a3038016c0ae049,31,0x16c02d0069010a01c404400ed01bc036c05680a8020202bc06a80a900f0040007f007b020c01e403f0109015401c005580ac00f802c005f008a⟩, ⟨0x1a807402d41600a905181e40b6057,23,0xa0011804f013e02d0049806e00d403dc03d009100ec035c054807800a602a008000fe00f6015007e807d⟩, ⟨0x1e20e806c835816a0a303c81c00b6058,58,0xc000e01ac0508019006a046008b808400c001b0036806a01f603f0029009100e801cc03a80d401ac02a403c007e021202a803800ab015801f000d005d022c00ac01880ff020202bc00e001f005c03d807c00fa00a602a008000fe00f6015007e807d006000bc05f008a⟩, ⟨0x15002a0146079034016c032008,7,0x540230027007403d001a80b2⟩, ⟨0x1720b5054828c13005b02c00e0010007,22,0x78008004a013c02a80b4016a03dc03d00d3015201e002980a8020003f803d805401fa01f40118091⟩, ⟨0x10007c03c41d00e407083781a80cd05c02d41640a9053029014009804401c00c0034,17,0x9d0146012c04080ce01d603c007080d8019a037406d00860128032c05f008a⟩, ⟨0xf10740364146079038016c0b0034,60,0x236014008e011a00000010035802301a0033c05101190114024405200a5014e01d806b00a900f0041803b80ae00f201f808480aa015602c000d001c003e00b807b00f801f4014c054010001fc01ec07e807d011c018402e8116005600c402a0030005e03fc08080af015801c003e0049⟩, ⟨0x11687c03981ca07883a01880b0056828c0b604c,23,0x27003100920178019404c80ba00c601e003b00cb020c01dc057007900fc04240550070015602b003e00b0⟩, ⟨0x9601f00f107403641880a9051816c098034,36,0x1860338025004b014200a804f0024010403c805c011e01da03c007380e501c2036c06e80da006e010805980a4014a029c03b007e021202a803800ab015801f00268049⟩, ⟨0x2b01500a303c81c40c005b,15,0x43001f0044017001e807d00530150040007f007b00a803f403e8035⟩, ⟨0x22d07883a01880b0056828c0b604c,38,0x16809a01460188032006501240398074002f0060018c03c007601ec03e007d00530150040007f007b00a803f403e80cb00ee01f808480aa00e002ac056007c015c02e804c8106⟩, ⟨0x7883a01b20a303c816c0b0034,57,0x3d00aa043005c8043013003800908099017404800200035023e016403400f5002e022c08e80a4014c03500548078020c042400d001c003e00b807b00f801f4014c054010001fc01ec07e807d011c018402e8116005600c402a0030005e03fc08080af015801c003e0049⟩, ⟨0x7c03580f107402d41600ad054028c0f205b,25,0x3d00aa043005c80430130022404c80ba01fa01f405200a60196041803c807e021202a803800ab015801f00580035⟩, ⟨0x3e01ac07883a016a0a805181e40b6049,32,0x2a00f802200b8024600e80200035016401e8084801a0038007c01700f601f003e802980a8020003f803d805401fa01f4018002f00c202b0038007c⟩, ⟨0x3c41d00a303c816c0b0034,55,0x22404580ba01ea02e00210082006e024c059812401dc037006f80ea01d2040c0910049009a029005280ae00ec03d807c00fa00a602a008000fe00f603f403e80cb020c01e403f0109015401c005580ac00f802c002e8116005600c402a0030005e03fc08080af⟩, ⟨0x12c83c41d00c805802b414605b,36,0x102026c03100c7018a0198090809201d6039c07280e301de03b0043808b00ce03d4031807800ec032c03b80ae00f201f808480aa00e002ac056007c016002e804c8106⟩, ⟨0x7883a015a0a905181a00b6058,55,0x48402c8068002e022c04480ed01b6037401b8042024c02e805200a500ec035005480780196041803c807e021202a803800ab015801f0058001a00ba0458015803101fe0404057801c003e00b807b00f801f4014c054010001fc01ec02a00fd00fa00c001780b3⟩, ⟨0x4b8100074034019a0b0054828c0f206002d8160092028,49,0x8400b0018003580a2014201bc00b80eb013c022806e80f201e800dc01c00a4014a02b805780b000ec0350054807800fc02a8055801a0038007c01700f601f003e802980a8020003f803d805401fa01f4018002f00c202b0038007c⟩, ⟨0x6a41e20e806c82c014607002d812406a02d,48,0x2000c007006b00b401a4067808500e201b004400ed022e037806d80ad020202bc06a80a900f0041803c807e021202a803800ab015801f0058001a0038007c01700f601f003e802980a8020003f803d805401fa01f4018002f⟩, ⟨0xa303c816c0b005502480d405a029,41,0x580108015c001004e000601b403500d6015201e000800320034007000f802e01ec03e007d00530150040007f007b006000bc03080ac00f800f001c8052012201d007e807d00e601500380075⟩, ⟨0x7883a01b20a905181e40b6058,63,0x2dc041804f017e00a008c806c0046027806780a1012604a4037006a01ee024403b00d7015201e004580f5008401ac0950128017002cc03c807e015402ac058010901960418022012700c202b0038007c01f4014c054010001fa01f403d012500ba0458015803100a800c001780ff020202bc07f007b⟩, ⟨0x3c41d00a905181e40b6058,68,0x90007805d801d00bc03080348085019a01c405e808901dc03ac075008002560330035812a011603d40210128008802e009380b300dc018c03d00ad01aa02a403c00fa00a602a008000fe00f603f403e80cb020c01dc057007900fc042405500ab0160018402e8116005600c402a0030005e03fc08080af015801c003e0125⟩, ⟨0x1e20e805181e40b6058,45,0x84000400d00028013002400f001d0035016404b0092806100f802b0029009100e801cc03800750034017408b002b006203fc08080af0038007c01700f601f003e802980a8020003f803d805401fa01f4018002f⟩, ⟨0xf107402a014606502d816006a007,68,0x10e041002f80ba00a2006005c003b001403c800900110048003401a002601f803e407b807a00a4024403980d4015201e0083007900fc042405500ab0158006800e001f005c03d807c00fa00a602a008000fe00f603f403e808d025a02c003a0075007e01c002e8116005600c402a0030005e03fc08080af00f800e801a80b2⟩, ⟨0x7883a01500a302d816006a007,42,0x880330012002c042012e01580148048807400e601d400d001c003e00b807b00f801f4014c054010001fc01ec07e807d007e01c002e8116005600c402a0030005e03fc08080af00f800e801a80b2⟩]
def os : List (Nat × Nat) := [(266,0x3e41e20e8064828c0b6058), (267,0x9601e20e8064828c0b602c), (268,0x1500a3038816c07002d), (269,0x7883a01920b905181e40e205b), (270,0x2a10d484001d00d006683241700a303c81800b6058), (271,0x12c06a01e20e805c02a4148088), (272,0x3c41d00c905181c40b6058), (273,0x15003c41d00c9054028c0f205b), (274,0x33d19bb12c04001e20cd06482a4146070), (275,0x7883b01d00c905181e40e005b), (276,0xe106c832414607902d816006a027), (277,0x3c41d00c9051816c0b0035), (278,0x1e20e8064828c0b6058), (279,0xd483c41d00a3038016c0ae049), (280,0x1a807402d41600a905181e40b6057), (281,0x1e20e806c835816a0a303c81c00b6058), (282,0x15002a0146079034016c032008), (283,0x1720b5054828c13005b02c00e0010007), (284,0x10007c03c41d00e407083781a80cd05c02d41640a9053029014009804401c00c0034), (285,0xf10740364146079038016c0b0034), (286,0x11687c03981ca07883a01880b0056828c0b604c), (287,0x9601f00f107403641880a9051816c098034), (288,0x2b01500a303c81c40c005b), (289,0x22d07883a01880b0056828c0b604c), (290,0x7883a01b20a303c816c0b0034), (291,0x7c03580f107402d41600ad054028c0f205b), (292,0x3e01ac07883a016a0a805181e40b6049), (293,0x3c41d00a303c816c0b0034), (294,0x12c83c41d00c805802b414605b), (295,0x7883a015a0a905181a00b6058), (296,0x4b8100074034019a0b0054828c0f206002d8160092028), (297,0x6a41e20e806c82c014607002d812406a02d), (298,0xa303c816c0b005502480d405a029), (299,0x7883a01b20a905181e40b6058), (300,0x3c41d00a905181e40b6058), (301,0x1e20e805181e40b6058), (302,0xf107402a014606502d816006a007), (303,0x7883a01500a302d816006a007)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 266 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x36b1af0d746ae3569aacd3069433a19a4cca5f22f897b0b744fa266127c93449724992288c645122310fc86c42a1f10e1c6ee34f19b0c385e227a12288d446622b1148868432214109082c4122050f906e43601af0d686b035019409d04281b20c003100b402e009 else 0x64db2158c2c5f62d31658a6c52623b10d880c3f61e30e186ec336113069832bca5d82e85684b0357fab3d59cabd545aa094eaa6552e296549ca435152895438a074fba67d31c91047da3dd1a88cd44321a50b284341f20f50587bd3a29cf0e747363959c04dd86dd) else (if page<3 then 0x8be45b22cf1668b1c52a27f13b88b443a21b10c884c41a1bd0b085742ae1530a885342961490a2850427a13b09c827c0be05b0288073ff9f26f5d7ae3d39e5af14768bb41d7aebc75d3a95d04e14706b821beadee6eab701b36d956c9b60daf6ce365932bd95aca9 else (if page<4 then 0xaa7d53aa97546aa15506a8153fa9f54f2a33516a88543ea0f4f8a7ad3d29e74f2a6ed3729b54ada55529e9494a1a4951d28df460a2ed1568a9453a2951468a14339f24f767a13bc9aaccc25a32c895dcaea531293948c9e24ed27391d48ba45b1e98f0470e359186 else 0x2ebd752ba75d12e5571fb7fdbe6aa3550))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 2, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 258) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg258 : ∀ k : Fin 2, 5841 ≤ seedRef (258+k.val) ∧ seedRef (258+k.val) < 5899 ∧ seedMask (258+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (258+k.val)-5841) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 258 ≤ i) (hi : i < 260) : 5841 ≤ seedRef (i) ∧ seedRef (i) < 5899 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5841) := by
  have h := origin8Pg258 ⟨i-258,by omega⟩
  rw [show 258+(i-258)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5841 ≤ i) (hi : i < 5899) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5841) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5841+(i-5841)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5841) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg260 : ∀ k : Fin 2, 5899 ≤ seedRef (260+k.val) ∧ seedRef (260+k.val) < 5945 ∧ seedMask (260+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (260+k.val)-5899) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 260 ≤ i) (hi : i < 262) : 5899 ≤ seedRef (i) ∧ seedRef (i) < 5945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5899) := by
  have h := origin9Pg260 ⟨i-260,by omega⟩
  rw [show 260+(i-260)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5899 ≤ i) (hi : i < 5945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-5899) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5899+(i-5899)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-5899) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg262 : ∀ k : Fin 4, 5945 ≤ seedRef (262+k.val) ∧ seedRef (262+k.val) < 5983 ∧ seedMask (262+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (262+k.val)-5945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 262 ≤ i) (hi : i < 266) : 5945 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5945) := by
  have h := origin10Pg262 ⟨i-262,by omega⟩
  rw [show 262+(i-262)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5945 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-5945) := by
  simpa only [show 5945+(i-5945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-5945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5983, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs260 : i < 260
  · by_cases hs258 : i < 258
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs262 : i < 262
    · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin9Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin10Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 38 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 38, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<38) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<38) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State11]
  by_cases h : i<5983
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5983 < 38 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5983) hj
    change Sat f (wantedMask (i-5983))
    rw [q]
    exact outGood f good _ hj
