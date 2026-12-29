import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x118839c00c004, 0xd7a888400c004, 0x10e004, 0x6f5c0aa04401a80b4010005, 0x54012005, 0x1a806402a005, 0x2a80d402a005, 0x11402a005, 0xdeb83a01b00cd05481c4030005, 0x1a80b404a005, 0x12400d404a005, 0x32813408a005, 0x35ebac912403581a807903881940b0005, 0x1ac912403e01c80d606a01c40b0005, 0xdeb821808c02600b0038010007, 0x5c012007, 0x13c01e007, 0x1b807c02e007, 0x2b80dc02e007, 0x1b80bc04e007, 0x3380dc04e007, 0x2b813c08e007, 0xdeb83c01000710338160092008, 0x1440650248048014009, 0x1e009, 0x42009, 0x124052009, 0xa2009, 0xdeb82a40c2009, 0x112009, 0xf8828810c00b, 0x6f5c10207f010007c02c00e, 0x126013, 0x13405a01f40f203801a80b4048014, 0x5500e805c02c0154088014, 0x2a80d4032015, 0x2a80d403a015, 0x2c815408a015, 0x12a015, 0x4d80ec03e01c00dc04c016, 0x13008a0430078038018, 0x1c20a20508100044018, 0x35921c8074039c1a00c904401e40b2019, 0x1bd7d7a83c01c008003881a00b0020, 0x184082021, 0x68ff3760f807901e0074022, 0xcf466ec144022, 0x35ea023, 0x9a02d00e803c01c00d4064024, 0x6f5c0e806c0340194088024, 0x3280d405a025, 0x6f5c0ec06e034019c08c026, 0x3b80dc066027, 0x1a40ce027, 0x14e027, 0x4620e8068031c15a0a9050021c05a028, 0xe506c03341920ad054828010e028, 0x5c02a410e028, 0x6a01e20c90548298148028, 0x4b2028, 0x1a1509402a414e08703400d4060029, 0x1af515005c010007c03881900a0029, 0x4b82480bc02000f2067030015c0aa029, 0x1af507801c40d2029, 0x67a415802c, 0x4ba02c, 0x3e80f406a02d, 0xdeb81e40d0065026811006a02d, 0xdeb82000fa074030813406a02d, 0xa603300ca05c028013408802d, 0x35ea0f003401940c202d, 0x3e81b40ca02d, 0x3e81c40da02d, 0x5e82b414a02d, 0x5e82b415602d, 0x6b81dc0be05782a814c02e, 0x67a415c02e, 0xa800e2031, 0x6854168034, 0x4ca034, 0xbc02000f20760308154070035, 0xbc02000f20760388194070035, 0x3c81d40aa035, 0x3c81d40ca035, 0x3e81e40ea035, 0x685416c036, 0x3c81dc0ae037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x5e00f207603a01a00b0038, 0x5e00fe07903a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x172039, 0xcdd832009003a, 0xcdd833009803a, 0x1ac7d2083580ac03a, 0x1a4106401c40d203a, 0x36179bb04301f80f803a, 0x6f5c1e00b8054826410e03a, 0x6f5c1e00c805c02a410e03a, 0x6a6b37603a, 0x3b, 0x6f5c10007d03a01b00b803c, 0x6f5c10007f03b01b80bc03e, 0x2040fe03f, 0x17e03f, 0x6a42000f907903a81d00d806082e0140040, 0x36ce1c907c83c81d00d806082e0140040, 0x7002000c105f02f0140040, 0x66ec180040, 0x26412e09201c0040, 0x7083040c2041, 0x1b6704081c80e2041, 0x304142041, 0x974182041, 0x328154092045, 0x18a045, 0x18e047, 0x6904190048, 0xa4028810006803281600a0049, 0x1c40a2049, 0x348207903901a80d2049, 0xd7a81e40d2049, 0x1af512c03c0100049, 0x2000f107403341920c4056821c0e004c, 0xa804c8258124023c10e04c, 0x6a7419804c, 0x2480b803c4100079038819c09e04d, 0xdb385c01e008003881a00ce04d, 0x6a7419c04e, 0x35ea0f004001c40d004f, 0x353a25c12405c01980a904001c40da050, 0x1c40c2051, 0x6b241a8054, 0x3c81640ae055, 0x3c81d40b2055, 0x6b241ac056, 0x3c81dc0b2057, 0x510218100058, 0x4081e40d2059, 0xd7ae904190059, 0x1b2059, 0x1ba05d, 0x1be05f, 0x35eba3f11087802000d8068033410e060, 0x36ce1e008003c81c20d806a834013e060, 0x10007403841ae0cf06482a4140060, 0xe484001f20f207503a01c20d806802e0140060, 0x10007e83a01ca0e106a8324140060, 0xf004001c20de06a8340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x6bd41c0060, 0x1b6715005c01e407203881b00d0061, 0xd7a83c0102061, 0xd7a83e0102061, 0x9601c2061, 0x9741c2061, 0x6bd40cc064, 0x6bd41c8064, 0x1b40d2065, 0x1ca065, 0x6bd41cc065, 0x6bd41cc066, 0x1bc0d2067, 0xd7a81e40e2069, 0x4081e40ea069, 0x36ce06b, 0x2040fe06f, 0x9742000f107403401600a50500238110070, 0x2000f1074038419a0ad0500238110070, 0x7e83c41ce0d80678324110070, 0x46010007903c41d00e607082b4144070, 0xd484001e20e706802b4152070, 0xe484001e20e8073834015a070, 0x8c01e20ec073838415a070, 0xd8589904b02480f804001e40f10740340160070, 0x23007903c41dc0ea0740384160070, 0x6d9c1e0070, 0x542070, 0x1b6704081e40e4071, 0xd7a82040f2071, 0x66ec1a2071, 0xa801e2071, 0x1b6707e03c80f8072, 0x35ea073, 0x2040fa075, 0xd7a8404182078, 0x6d9c1f0078, 0x1f2079, 0x6bd40fc07c, 0x6bd41fe07c, 0xfe07d, 0x1fa07d, 0x6bd41fc07e, 0xd7a83e01c0081, 0xd7a83e01e0081, 0x202081, 0x11683401600a20500248110086, 0x118828813a086, 0x10e828813e086, 0x118828813e086, 0x6082e0152086, 0x2a4112087, 0x116087, 0x74036019e0c90580280118087, 0x33c11e087, 0x126087, 0x1140278138087, 0x1140304142087, 0x31c14e087, 0x37ae1a907802e0152087, 0x15087242000f207883a81ca0d0064830415a087, 0x67832418e087, 0x73832418e087, 0x7201f20e706c0340192087, 0x4620d00580280116088, 0x1d00e5066832418c0b0056828011c088, 0x12e08c41a00cd056828011c088, 0xd403a01700b00548298148088, 0xfd07283601aa0d006482b4152088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7201d00e506c0334192088, 0x324152089, 0x22207403601a00c9063028812408a, 0x33415a08d, 0x6f833c18e08f, 0x7501e80dc06c0354188094, 0x492098, 0x6082e4152099, 0x7703900fc07283841ba0d0064831415209c, 0x3b80fc06e835019809c, 0x7083741aa09d, 0x3bc0fe06f835819c09e, 0x3841820a1, 0x35ea0a3, 0x5a82b41520a5, 0x7282b41520a5, 0x39418a0a5, 0x39c18e0a7, 0x3c41620a9, 0x6082e416a0a9, 0x6082e416e0a9, 0x7c83041720a9, 0x7201d00d806803241880a9, 0x7201d00e106c032418c0a9, 0x3900f106c032418c0a9, 0x3900e706c033c1920a9, 0x7201ca0e106a83401920a9, 0xd7a83a41920a9, 0xd7a83c41d20a9, 0x4ba0ac, 0x7e830417a0ad, 0x1af507083641920ad, 0x7883b41ca0ad, 0x7e83c41da0ad, 0x7f830417e0af, 0x7883bc1ce0af, 0x1820b1, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0x11404001fa0ec07283841aa0bc, 0x3fc1be0bf, 0x1b6708083c81c20c1, 0x1b6708083c81e20c1, 0x6a83341920c5, 0x6c83541920c5, 0x7283541920c5, 0x73835c1920c7, 0x3c41a20c9, 0x7083641aa0c9, 0x7c83841b20c9, 0x7f83841be0cf, 0x3c41c20d1, 0x7f83841be0d7, 0x6bd41cc0e4, 0x1ce0e5, 0x7f83c41de0e7, 0x35ea0eb, 0x5420f0, 0x35ea0f3, 0x37ae129, 0x37ae135, 0x37ae137, 0x37ae149, 0x37ae14d, 0x37ae155, 0x37ae171, 0x37ae179, 0x4621a9, 0x4621af, 0x4621c1, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4421d5, 0x4421dd, 0x43a1df, 0x4461e1, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x9704b0248, 0x33cd9bb, 0x6bd75399bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x36cdaf5, 0x6082dc152086, 0x6c2f5ea26412c09203e01000788324160070, 0x6bd73760a8, 0xdebebd41000790388160092038, 0x1af5d1f87c01e20e8070834015a070, 0x6bd7593ac7d2087201d00d005481e40c2059, 0x6bd748214806401a009a005, 0xd7ae6ec1e2041, 0x35ea1c807c03a01aa0d00668324152086, 0xd7ae6ec1e2029, 0xd7ae90747e25d11004001f00f1054829810c028, 0x1af5cdd83c414c08604081a00b0005]
def ts : List Step := [⟨0xd7ae6ec1e20a604302040d0005,58,0x76810a02200398037011701560124078803a01c6026407d008e011e05400928127026204ac065012f026e04d8099014901dc045405b009d018a04fc09e813a0176050009f002e01de00bc07f00f40218047005f00f70288010407f813901d003a4066006f0298051c01d814e⟩, ⟨0x19bb05a021810007903a01a007003701a80b404e024,13,0x420060018c01a005800ba0478092013c028605040330067⟩, ⟨0x25808003f41d00e507083541920c1,3,0x258077009e⟩, ⟨0x6bd73760f104301a004e005,44,0x1bc028405d008700a6015004481520222038c047008f01180544004811c0176050809d814000bc01540a280be01ee051002700f5027c00b8077802f008203fc09c80e801d20330037814c028e00ec0a70036⟩, ⟨0xd7ae9043c01de0e405e02000f107383841520a004f01f00f207403801a00c0038,16,0x1da044005680e3013203e8047008f00b402e806080c00238051005d8115⟩, ⟨0x35eb9bb07882180d0027,70,0x25004b00dc041006200c202aa04c409781360264032c09381260160052405980ee022a02d804e80c502a404140298032009802940500013002800040aa014f006c049009e013f027a04e808d00bb028003f807a010c0238017802a8145017c03dc0a2004e01ea04f801700ef005e010407f813901d003a4066006f0298051c01d814e⟩, ⟨0x1af5d64e9043c010007083781a00ad05001940c0045,6,0x3a8078010e040404b8099⟩, ⟨0x6bd73760ff07882181020650228098010004,53,0xe002a004000900830114045008b0157026204d80000149016603b808a80b6013a031409e013f027a04e808d00bb028404ec0a000fe01e8043008e0055028a04f801700ef005e02f807b814401fe04e407400e9019801bc0a601470076053808c80a4⟩, ⟨0xd7ae6ec1e208603e81a00ca008,56,0x20e039c09c012d02500380043811101c60240012808e011e01a00460158000e01d801880260188011c02100210186030808f013c028404ec0a000fe00bc05580518032008204e407400e900760538029804e01ea04f801700ef005e02f807b80cc028e01bc0a60144⟩, ⟨0x6bd73760f104301a00ca008,56,0x2aa04c409780cb026c04c805800b1029203b808880b6013a0314047005d0206016802c00ba0180056402980a4024804f009f813d027402ec0a000fe0218047002f0055028a02f807b8144009c03d409f002e01de00bc07f813901d003a4066006f0298051c01d814e⟩, ⟨0xdebebd74821e00ee07202000f107283841520a004e02040ec06803381800b2026,13,0xc00154030c01980ea00ee026007c00fa011c023c07f0115⟩, ⟨0xd7ae6ec1e20e504302040d0067,60,0x212040004380ba00a402f002c815b026204ac0970135026c04cc0648149015c03b808a80b6013a0314092013c027e04f409d00bb028404ec0a000fe0218047002f004e01ea055808c010201fe04e407400e90076053802b80be01ee03300a20055028a051c037814c027c00b8077802f⟩, ⟨0x35eb9bb07882180d0008,45,0xde0174021c08880e300a80224047008f00ba02300ae0057014002840ad01240278047005d81420276050002f0055028a02f807b8144009c03d409f002e01de00bc07f813901d003a4066006f0298051c01d814e⟩, ⟨0x6bd73760f104302000d2064,69,0x6b00d201b80600100018602440758099013003b8087809a01c403e00a5008f011804f00a1013b028003f807f813901c604440970133025604c409b0127019204dc0a3005f00f800ec0a7010801ea03a007480a701e8043008e0143028201980508057017c03dc066014400aa05140a3806f029804f801700ef005e02980500067⟩, ⟨0x35eb9bb07882180c8008,82,0x88027005001a801180240180000401100c3000601d80758090010e038807c009801b403f008080ee011a02a004e80c502bc00d402b80a00142047c091013c028404ec07f005e00aa0514027013e005c00bc02080ff0272038c088812e026604ac0988136019204dc0a3005f00f800ec0a7010801ea03a007480a702ba02f807b80cc01e8051c086006f029804700a20143028201980778067⟩, ⟨0xd7a87803bc1c80e006a01e20e706483041720a904f0204080028,25,0x6e0092042801d00ed01e6044007d80fa01320404077009d018a043008e014401ee010407f813901d003a401d8111⟩, ⟨0x1af5cdd83c410c008,69,0x680084030404800ed013202600880029013403ec07d002a0294023c04601600144014c052015f024a049c098812b019404bc09b81360264051808880e300be01f0053815d0278050c0a08066028404ec0a000fe01e8043008e00be01ee0510084004e01ea04f801700ef005e010409c80e801d20330037814c028e00ec0a70067⟩, ⟨0x6bd73761c80788218100065,62,0x4c0090026201140400136029a05240438051011001580450076022003e007d0121024804fc09e813a028404ec07f010c0238017802a8145017c03dc0a2004e01ea010407f813901d003a4066003b029c006c08a80ee013400700b0813c028e01bc0a600a4011e02380460140027c00b8077802f⟩, ⟨0x35eb9bb0788218100065,50,0x8b00c400c20160045809900a204c0058012902c4023c0460124028201980a000fe0218047002f0055028a02f807b8144009c03d409f002e01de00bc07f813901d003a4066003b029c0454077009a0038058409e014700de05300520067⟩, ⟨0x1af5cdd83c410c065,52,0xf0005c0b00020024e032009880ca025e007809b8136026402bc0580149016c058c052013f027a04e805d8140027c00b8077802f01fc03d0086011c017c03dc0a200ff027203a007480cc0076053800e811501dc026800e01610278051c037814c⟩, ⟨0x1af5cdd83c410c081,78,0xf800f005000040600023004800100618022012001d80758087013003e007100fc020204c4095812e00be036806481360266023403e00ae029202a00ae00b6024404fc09e813a0176050809d80fe01e8043008e00be01ee051002700f5027c00b8077802f01fe04e407400e9019800ec0a70018003a006408a80ee013400700b0813c028e01bc0a600a0023002840b20067⟩, ⟨0xd7ae6ec1e2086,43,0x25805d008700a8022402e808e02bc02300b28057014002840b200ee013400700b0804e017c015407a80f700bc05140660124027802ec0a1013b028004f801700ef005e03f80a3810c00de053008e0144⟩, ⟨0xf883a01b00d006482b41520a2050021c05a028,6,0x1b80e4026e04d006700d1⟩, ⟨0x35eb9bb07883841920c6,51,0x2c02180800142024806b0128026003e8072013c023404ec086011c019c0344001004e01ea04f8017002f013c029c05f00f7028802e40a48167020203b802080ef022a03fc09c80e801d200e40b3006f029800ec0a700fe028e04fc09e813a⟩, ⟨0x35eb9bb0788384192080,38,0x3000380102029408b808301b0035c0b4014902ce0404091813c027e04f409d00ef027603f805f00f70288010407f813901d003a401c8166028e00ec0a7011501dc01bc0a60067⟩, ⟨0x1af5d2085e019008003c80e006e035,11,0x30002a005800b6017003d808e00f002ec0548144⟩, ⟨0xd7aeb242f00d006482b415208804001f00f206803080e006e035,14,0x6f00a1010e023c029805000b8017402c00ba018004700a200bb⟩, ⟨0x1af5cdd83c4100068,54,0x3f010d0010021c030008f000a0018022005b004201500b5811e028404ec07f010c023803340050002008203fc09c80e801d200ec088809a02d205a802a80f6009c03d405f00f700de05300a2005e007205980a70147028004f801700ef005e049009e0067⟩, ⟨0xd7ae6ec1e2080,60,0x10e000c087007601be00dc0b380d3025604d409b81360164029c0b6001c013405a4088816a024804f00a1814100cc050809d814001fc03d0086011c0004033402f00be01ee0510084004e01ea015407b013e005c03bc017804101fe04e407400e900720598037814c028e00ec0a70067⟩, ⟨0x6bd73760f1,51,0x2b003f8060029601ec03c0168006e04dc0a480b501dc045405b00c502da03fc020813901d0042005f00e901ea03dc01c80cd0004059801d814e021801bc0a600fe024004f009f813d0274047005d80a90288050009f002e01de00bc0a38067⟩, ⟨0xdebebd41e00c805481e40b0049,9,0x6500bc02300a400b701de02d00a20067⟩, ⟨0x6f5f5ea0f004001a00b0049,11,0x5800d00a0007601e403e812001de01e805a0144⟩, ⟨0x6bd73760c8,27,0x19406600f700de01c80b8002d02de01880470078027804fc09e813a023802ec0a0013e005c03bc0178147016805b80a20067⟩, ⟨0x6bd7376081,31,0x3c808b80dd01a8036403600f801f2025406600ee022603dc083009a00de027003900c6018e046808e00bb017002d00b7014401fa038c0b88147⟩, ⟨0x6d9c1f20f207403841920c606082e0152040,4,0xda03e40770113⟩, ⟨0x1b6707c83c81d00d8068032418c0c105c0280110040,2,0x3680e1⟩, ⟨0x6bd42e00f0040018405a029,11,0xf402300480136047005d803f0236021805a0144⟩, ⟨0x1bd7d7ae7a41f20f006483181820b8054821c100040,28,0x1ba03c001e0108009e01c0020004102ea02680b9811d0246047009f004d023603f407180d501d0019001f8039016805100830067⟩, ⟨0x6f5f5eba9dcf489701e00e006482e01600a9050021c100041,25,0xcf01ca023c0200085005605d4043009b00580268091811c0176046c07e80e800c8020c042003f007202d00a20067⟩, ⟨0x1bd7d7aea773d20f907803401920c105c02a410e080,21,0xf9012a044c038817700e601d00bb00bd017e046808e00fd01ae020c042003f007202d00a20106⟩, ⟨0x36ce10007903a01c20d5068032418c0a9051028010e060,11,0x3480760093013004c009500e401f2044806700d1⟩, ⟨0x6bd73760e106082e010e060,46,0x6d80ff00c000f804100a000180034044008702f2022804a01230248050807e80e3000403a003200d001ae020c042003f0072041805f017802e405c405c00b402dc051c01700ef005e04ec09e00ee021604700a20067⟩, ⟨0x35eb9bb0708304170087,39,0x3e4096010101b801000428175010c026c04f817a01dc048c08e00bb005c03bc017811b017003f407180e800c804f006800d70106021001f8039028e02d00a2017202dc04ec0b88067⟩]
def os : List (Nat × Nat) := [(337,0xd7ae6ec1e20a604302040d0005), (338,0x19bb05a021810007903a01a007003701a80b404e024), (339,0x25808003f41d00e507083541920c1), (340,0x6bd73760f104301a004e005), (341,0xd7ae9043c01de0e405e02000f107383841520a004f01f00f207403801a00c0038), (342,0x35eb9bb07882180d0027), (343,0x1af5d64e9043c010007083781a00ad05001940c0045), (344,0x6bd73760ff07882181020650228098010004), (345,0xd7ae6ec1e208603e81a00ca008), (346,0x6bd73760f104301a00ca008), (347,0xdebebd74821e00ee07202000f107283841520a004e02040ec06803381800b2026), (348,0xd7ae6ec1e20e504302040d0067), (349,0x35eb9bb07882180d0008), (350,0x6bd73760f104302000d2064), (351,0x35eb9bb07882180c8008), (352,0xd7a87803bc1c80e006a01e20e706483041720a904f0204080028), (353,0x1af5cdd83c410c008), (354,0x6bd73761c80788218100065), (355,0x35eb9bb0788218100065), (356,0x1af5cdd83c410c065), (357,0x1af5cdd83c410c081), (358,0xd7ae6ec1e2086), (359,0xf883a01b00d006482b41520a2050021c05a028), (360,0x35eb9bb07883841920c6), (361,0x35eb9bb0788384192080), (362,0x1af5d2085e019008003c80e006e035), (363,0xd7aeb242f00d006482b415208804001f00f206803080e006e035), (364,0x1af5cdd83c4100068), (365,0xd7ae6ec1e2080), (366,0x6bd73760f1), (367,0xdebebd41e00c805481e40b0049), (368,0x6f5f5ea0f004001a00b0049), (369,0x6bd73760c8), (370,0x6bd7376081), (371,0x6d9c1f20f207403841920c606082e0152040), (372,0x1b6707c83c81d00d8068032418c0c105c0280110040), (373,0x6bd42e00f0040018405a029), (374,0x1bd7d7ae7a41f20f006483181820b8054821c100040), (375,0x6f5f5eba9dcf489701e00e006482e01600a9050021c100041), (376,0x1bd7d7aea773d20f907803401920c105c02a410e080), (377,0x36ce10007903a01c20d5068032418c0a9051028010e060), (378,0x6bd73760e106082e010e060), (379,0x35eb9bb0708304170087)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 337 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3ed9f18f8075739c1cb0e2070e3791bb4dd26e43641a90d1c681339997cc9a6192fd141076e3b11c00dd86da35a1aa0d0465031115a08f844821e10e085042020b10387f825611f08e844821e10807e03ec1840c1058822010a06e03601ac0ca0460220078012008 else (if page<2 then 0x634b179864c2d612affd7f6bf45ee2f09754b8f5c2ad7d6b8b3b59b2c95644b21565ab2957caa85512a79532a9854a29f14d2a6352e2909436a14509a8494229f04f727b13b49be4dda6d53529a74d1267d25a8f1476a29114489644a22290da85942b214d08283c else 0x84e426611b07183541720b505281fc0e60710367fd3fd9fd4fe37ea3f41f84fb87dbbe81f20f717b6bd35e8af3879bbc99e40f11776bbb1db0ed7757ba8dd06e8173f39e1ce2e64730b921c1ce096ff37f5bf0de46eb3745b86dbe6ddb5d5acad37692b31d966caf)) else (if page<4 then 0xa50d25a91f489a43d20a90347fa3c51c68d5466a2ad0c283941b9ff4efe7213889b84daa68732795249fa48d2128ffc7be3d71e68f1c76639d1c38e0c6aa3431968ca462e30d1828b9c5a2289142894c48623b0e9870437a1bb0b985c42de16d0ae855c2aa1530a6 else (if page<5 then 0xc32618f0c5860c2f6177097834c1960c706182fc1760b7033817c07e02aff57e0befdf7afbb7dcbe75ea6f2f76fbaddc8ae21703b6bdb42d5f67fb3a59aac95638b1ad822bd55e0ada56c2b5d592abc55deae955faacd52ea6f4e4a71d3529914c3a5bd2d295f4ad else 0x1b15d89ec4761bae9d72ead354fa6ed36e81f3c586ec3561a70d1865))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6264 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6264 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6264 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6264 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6264 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 5, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 325) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg325 : ∀ k : Fin 2, 6588 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 6665 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (325+k.val)-6588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 327) : 6588 ≤ seedRef (i) ∧ seedRef (i) < 6665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6588) := by
  have h := origin7Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6588 ≤ i) (hi : i < 6665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6588+(i-6588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg327 : ∀ k : Fin 2, 6717 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 6768 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (327+k.val)-6717) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 329) : 6717 ≤ seedRef (i) ∧ seedRef (i) < 6768 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-6717) := by
  have h := origin9Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6717 ≤ i) (hi : i < 6768) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-6717) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 6717+(i-6717)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-6717) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg329 : ∀ k : Fin 2, 6814 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 6871 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (329+k.val)-6814) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 331) : 6814 ≤ seedRef (i) ∧ seedRef (i) < 6871 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6814) := by
  have h := origin11Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6814 ≤ i) (hi : i < 6871) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-6814) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6814+(i-6814)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-6814) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg331 : ∀ k : Fin 6, 6871 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 6934 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (331+k.val)-6871) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 337) : 6871 ≤ seedRef (i) ∧ seedRef (i) < 6934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6871) := by
  have h := origin12Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6871 ≤ i) (hi : i < 6934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-6871) := by
  simpa only [show 6871+(i-6871)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-6871) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6934, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs327 : i < 327
  · by_cases hs325 : i < 325
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin7Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs329 : i < 329
    · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin9Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs331 : i < 331
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<43) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<43) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State13]
  by_cases h : i<6934
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6934 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6934) hj
    change Sat f (wantedMask (i-6934))
    rw [q]
    exact outGood f good _ hj
