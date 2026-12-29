import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0x66e800c004, 0x6a6800c004, 0x6f5c08802400a0030010005, 0x124012005, 0x2a812408a005, 0x35e80d4064013408a005, 0x35e80d4066032008a005, 0x29006802c0134092005, 0x124012007, 0x5c01e007, 0x9c02e007, 0x2b812408e007, 0x33812408e007, 0x33815c08e007, 0x6f5c0a00300100038018008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0xa401a00ce05702a8140092008, 0x198e0248048014009, 0x1a009, 0x1e009, 0x66e8032009, 0x970092009, 0x9600b, 0x353400b, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x1e00d, 0x1e80b404a00d, 0x13405a00d, 0x11a00d, 0x4b815c06e01f00bc04c00e, 0xa703380dc05e028013c08c00e, 0x13c03e00f, 0x11e00f, 0x2a013, 0x2e013, 0xa6013, 0x3534013, 0x5500b805802a8148088014, 0x5500e805c02c0154088014, 0x4c80e4032015, 0xf403a015, 0x3a81540a6015, 0x5580ec05802b814808c016, 0x5580ec05e02c015c08c016, 0x5580ec05e02c015c0a4016, 0x2b807c032017, 0x4c80e4032017, 0xcc03601700a004c8258110018, 0x492018, 0x8403e019, 0x4c80e4042019, 0x3c80e4052019, 0x5e0100079034015406a019, 0x3c80e406e019, 0x5e0100079034015c06e019, 0xbc02000f2068033815c070019, 0x3c8104072019, 0x6c826412a019, 0xcdd021803c01c, 0x3e80f405a01d, 0x3e80f406a01d, 0x3e810407a01d, 0x24803e818007a01d, 0x3e81740aa01d, 0xcdd663413c01e, 0x13e01f, 0x50018008002080f0070020, 0xcdd0218082021, 0x33d00a80510218050022, 0xcf466ec144022, 0x186023, 0x6f5c0e806c0340194088024, 0x5680f405a025, 0x5681b405a025, 0x6f5c0ec06e034019c08c026, 0x2000e806082d415a0a90500220080028, 0xd403a01700b00548290110028, 0x4b2028, 0x3c80e406a029, 0x3c8104072029, 0x25c03c8180072029, 0x1a40d0987001fe0c104e81e4072029, 0xd0a679c15802c, 0x4ba02c, 0x5680f406202d, 0x97006202d, 0x3e80f406a02d, 0x3e810407a02d, 0x5c010007103701a009a02d, 0x3e81b409a02d, 0x3e81b40ca02d, 0x56829411a02d, 0xd0a679c15c02e, 0xd20684c168034, 0x3c8104072035, 0x3c81d40aa035, 0xd20684c16c036, 0x3c81dc072037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00b0038, 0x25c12401e40c0039, 0x172039, 0x68fc1900c005d012008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x6f5c10007d03a01b00b803c, 0x17a03d, 0x1fc0be03f, 0x7002000c105a8274132040, 0x4b810007603341820b505682a4140040, 0x7002000c105f02e0140040, 0x5200d0058028012408c044, 0x5500e805c02c01540a4044, 0x2a8134092045, 0x328154092045, 0x32815409a045, 0x3a81540a6045, 0x1b40ca045, 0x53819c06e02f013c094046, 0x5580ec05e02c015c0a4046, 0x2b813c092047, 0x33815c092047, 0x33815c09e047, 0x3b815c0a6047, 0x1bc0ce047, 0x6a68190048, 0x192049, 0x78836019a0c906182b411004c, 0x7301d80dc066832818804c, 0xd646a6c3980ec06e032818804c, 0xd646a6c19804c, 0x3e81740aa04d, 0x3e81b40ca04d, 0x4001dc0e106f03701a00cf06182800c004e, 0x6a6f47e0ff07883bc0ca04e, 0x8003c41d80cf06182bc0e004e, 0x10e83f41c20cf061827011c04e, 0xd646a6c19c04e, 0x3f817c0ae04f, 0x3f81bc0ce04f, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81d40ca055, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x3c81dc0ce057, 0x3f81e40ee057, 0x6bd358e17806b035010007d03c81a00ce058, 0x5e010007903b01d00d0058, 0x1ba05d, 0x1fc0de05f, 0x1be05f, 0xf004001fe0e106c033c140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xd916c2c1c0060, 0xd85830c0cc064, 0x3e81e40ea065, 0xe6067, 0x1d2069, 0x6c8c18606a, 0x18606b, 0x4ba22308003c41d00d00500238110070, 0x8c01e40f107703a81d00e106d02e8160070, 0x12c07c02000f10740334160070, 0x6d9c162070, 0x8b02000f207883a81d00df06e8340174070, 0x542070, 0x1b6707e03c80f8072, 0xea073, 0x1ea075, 0x1f2079, 0x1fa07d, 0x1fe07f, 0x186087, 0x8b41a00b00500238118088, 0x9603500e805c02a4148088, 0x2a4132089, 0x324132089, 0x8841b40ba04f027012408a, 0x18608b, 0x8b41b80bc050027412808c, 0x8c41b80bc050027412808c, 0x2b413a08d, 0x37413a08d, 0x33c13e08f, 0x37c13e08f, 0x186093, 0x5a8274132095, 0x6c82e4132095, 0x37c13e097, 0x384142099, 0x5c82d4152099, 0x3900d80680324186099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0xcdd663413c09c, 0x13e09d, 0x5e82d415a09d, 0x6082f415a09d, 0x7e82f415a09d, 0x6082f416a09d, 0x7e82f416a09d, 0x70837419a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0x70837c19e09f, 0x70837c1ae09f, 0x7f83841be09f, 0x7002000c105f02f01700a0, 0x1860a3, 0x5a82b41520a5, 0x9741da0a5, 0x4ba0ac, 0x7883b419a0ad, 0x7e83c41da0ad, 0x3e80f807a83901a80b4, 0x7e830417a0b5, 0x36ce0bb, 0x8a02000fd07a03b01b80bc, 0x8c02000fd07a03b01b80bc, 0x3fc1be0bf, 0x18a0c3, 0x1960c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x337a0c3, 0x33cc0c3, 0x35ea0c3, 0x7e83841ba0cd, 0x7f83841be0cf, 0x3c41c20d1, 0x3e80fc07c03d41c80d4, 0x7e83841ba0d5, 0x7f83841be0d7, 0x3fc1de0df, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae12f, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae171, 0x37ae179, 0x43a197, 0x45a197, 0x45a199, 0x462199, 0x4441a9, 0x4581a9, 0x4621a9, 0x4581b5, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x45a1cd, 0x4401e1, 0x4501e1, 0x4601e1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4581f5, 0xa804b8258, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0xdb, 0x8003841aa0d00618274132060, 0xd8583f818607e, 0x1b0b06181e40d2029, 0x4001fa0f107083781a00cd06182b4140060, 0x3481a130da03d01780ad0548264128034, 0x1b0b06181e40d2049, 0x1b0b06181e40e2069, 0x1a9bd2005e02000fd070834018609904001fc0f20680300138098039, 0x6c2c186051, 0x36160f006182000f2060, 0xd85830c0fc07c, 0x3900f106c0324186099, 0xd858404186079, 0x1b67d4d07002000ff05c0264080036, 0xd85830c0f2061, 0x6d9c3c010007903841b00d5068028013e060, 0x6c2c3e00f1076030c0f2069, 0xcdd066032c0dd06c03581860a004f0264110018, 0x7242000f107403841b00c305d02800e0060, 0x6d9f3741e008003841b00d7068030c140060, 0x1b0b06182000f2059, 0x6c2c3e00f1077030c0f2069, 0x6c2c3e00fd078830c0f2069, 0x1b0b06b035018608003f81e40d0038, 0x1b0b06b03501980c806181a00b0056, 0x148034019c0b005702a814009a049, 0x3617a9b0e607001fa0d606a03201860a004001e40e2068, 0x36cfa9ad0987002000fd05001e4072019, 0xd7a6a682900d606a01a00ca058028012408e045, 0x1b0bd4d03581a80c806182000fa079, 0x1bd7d2006601c20d806182dc13207d03c81d00d00650300110072018, 0x6d9f47e1c008003fc1900b805b8280090040, 0x6c2c3c20d80618264100079, 0x1b0b07f83601aa0c304c82000f2049]
def ts : List Step := [⟨0xd8583fc1b00c304c82000f2049,36,0xee01d0051007d01300254049008e024c05180a5013301e80274059812701dc03f008100f701d0039c098813d013e052409a80f10264031405080a6014e04dc041812e⟩, ⟨0x1b0bd4d83501980c303401700b0049,24,0x5000980120000003000680048014002001d80040092010e0498024812701dc03f007e80ff01ee03a00738131⟩, ⟨0x6c2c1b00c304c82000f2049,48,0x282003009e00020090001c091801100200494009806c0242009c00c814c01de03cc07c014b025c020c06c80ea01dc03b002480fc01ee01b407080f601d203a00738131027a026804f014901e204c806280a1014c029c09a8137⟩, ⟨0x3617a9a07e83601a80c304c82000f2068,46,0x19014400d203100a000b90266034c05900ba01820488076809e013e02e0088810f020c044c09a0082029a04f00240123024a01b0070806d01b201240a480c501e204c805080a6014e04dc09a80f601d203a00738128⟩, ⟨0x1b67d4d07002000ff04c81e4072019,4,0x26c00ec01c0069⟩, ⟨0x1b0bd4d03601a80c304c82000f2068,51,0xe8051009101460250032814f027404cc06b80b301f0053809e0106021e040c02401130220048c05c0134024a020803600d901d403b8024810201ee01b407080f601d203a0073813d013c027c0a4813501e204c806280a1014c029c09b814d⟩, ⟨0x6c2f5361c006c030c17c09e04c82000f20740328154072019,41,0xb90222034809a008700d401e00398029007600a805d00c1024e03b8092012201da03fc07b806d01c203d807480e801ce04f404d009e029203c409900c5014202980538135026e05340348128⟩, ⟨0x3617a9b0e003601860be04f026410007d03c81a00ca055,46,0x420087017001e0035004a01b00168025806f00dc017406e005600d000cc0a8812701dc049009100ed00da038407b00e9013402780a480f10264031405080a6014e04d409b814d00d2019404a010201ee03a0073813d⟩, ⟨0x1b0b07f83601a80c304c82000f2068,60,0x54051c014806300f001ac04380c701a4041408900b9021c0434086015200c8019404c80a20128026009980e401e8035c05980ba01820488076812701fe040807b806d01c203d807480e801ce04f404f809a013c05240788132018a028405300a7026a04dc0a68092024c05400770128⟩, ⟨0xdb383601a00c304f0270132048,16,0x24a01ac09180c70090044406580b90174030406c80eb009201b40708128⟩, ⟨0xd8583601a80c304c82000f2068,71,0x13006e0056000601a000d80000066005400e0018001600b003c8031004a008403d804d00f800b8048007f0144024c04c8097011c050004a80d501ac055004380ef01a604a807c0153012404980a800ea0092049c07700f601d203f407f0100020403dc07400e7026204f404d009e0138027c0a4813501e204c806280a1014c029c09b814d⟩, ⟨0x3617a4011683a01be0c304f8264100079038015c0aa028,44,0xc4018003380c600d2013c02f0107012e02d4054012a0180035c09100ed020403dc09a80f1026404f406280a1026e029805380ab01ec03a407400e700ac037009000ad00a002dc0238123024a02d006c8049⟩, ⟨0x6c2c1b00d40618264100079,75,0x1b802b805c0128003c099801e004602cc04380b501f0005801a00d2017c034c09d00430196055804a80b70278011c024012301240494093006b0104037002b01050208031c09000ac027602ac0568050025e04ac05281550168036407500eb0092049c07700f700da038407b00e901d0039c098809f013402780a480f10264031405080a6014e04d409b814d⟩, ⟨0x36160d80618264100079,19,0x55009c012902ae05340a480ea01ec03a407400e7026a03c409900c5014204dc05300a7⟩, ⟨0x36160c304c82000fa079034817009a048,47,0x138035006000b40164037005c01b8015809000b7015a011c028012f0256029405a00d90092049009100ed01ee04d40628123024a01ac03680e101ec03a407400e7012802480930082019003b80648158014204dc05300a7⟩, ⟨0xd85837418609d04c82000f2048,47,0x1a002b0033003a00a800d806e009400a404480780144019404c0159012804cc059808701f00348069809a01d4049c07b00e901fa03fc08100f701d0039c098813d019402480930082019003b80648158014204dc05300a7⟩, ⟨0x6f5f6cf9e7cdd09702000ff06e03641900b7050027413208003c81a00c0055028012007200e,26,0x2c0055001e02f400f80bb021c03400a4006a00c000ec01a8037002c00f0019806802480488081012500d601b40708069⟩, ⟨0xdb384001fe0dc06a03201860b705a82b414009d04c81e4090039,28,0x8e04b4029006101e4052008f810e021402ec06680c201ce02d006c80490248048807680b102460494035806d01c201a407c80bd⟩, ⟨0x6c2c1be0c304e826410007903a01a009001f,68,0x1ba021408a8087021802200a4006e00c20164030015c00ba037002b015b0044023807800a200c604cc0950069012c019004b806501320394073012702480488076810201ee04c409a8132027a031404900c9012a049804100ca01dc0120091812500d603200ac00a1026e0298053806d01c203d807480e801ce0364024815a⟩, ⟨0x2000fd07a03c41b80bc056828013a094,4,0x1c602f006f00bd⟩, ⟨0x36160df061827413208003c81a009001f,64,0xb604c0040807f015a00b8090003000a000cc029806800aa03700af00d10184025c0a000a200c002b8099809300c4025005800af02ba03a809100ed0200040408100f7026a03c4099013d018a0494035806d01c203d807480e801ce02480648095024c020806400ca02b0028409b80a6014e03b80ad009c⟩, ⟨0x1b67d2004001e20dc06182b414009d04c81e40ea055,12,0x2bc03080678060015c018804a00b0015e03a809100ed⟩, ⟨0x258074037016a0ad054828013a099,9,0x108016c02ec06d00c6019a030805b80bd⟩, ⟨0x6c2c1e20df06e030c1780a004e82500f2069,27,0x3e007a813f0152047005e00bb01d403840508137014c029c05280ab01ec03a407400e7017a037009000ad025e01400958128⟩, ⟨0x1b0b11603c41860b805482200f2069,16,0x1b604e4027811c0210029405580f601d203a00738120015a04bc028012b⟩, ⟨0x6c2c3e00f106f830c0f2069,9,0xf801ea04fc09f00ea01ec03a407400e7⟩, ⟨0x36160df06182f013a09904001e40d2048,63,0x2200ac8133016603e0071008601b6013c08b01630186058807280e601d4049c09a8092024c020807700ab016e046c084811d01be047808d0164026403240b080dc024002b409780470168048c092806b0190056003680e101ec03a407400e701b20124028012b014a056806280a1026e029805380b1⟩, ⟨0x1b0b06f830c13a09904001e409001f,44,0x8a0118030806a019c01bc0b2806002c2037009000ad008e0140097812b014a057c05a0124024403b407d80f7018a0120091812500d603200ac00a1026e0298053806d01c203d807480e801ce0364024815a⟩, ⟨0xd8587c018609904001e40d2048,32,0x11005640998087016602a807c00ab00a004fc097812b014a03a809380f601d203a00738135026402480930082019003b80648158014204dc05300a7⟩, ⟨0xd8587001fe0c806182741000790340154090029,20,0xd401500290065012804cc0598124024403b408100f7027a01ac03680e101ec03a407400e7⟩, ⟨0x36161c0061827413208003c81a0090029,31,0x1c4035006000a401440a0012a02d0049009100ed026a0328035806d01c203d807480e801ce02480930082019003b80648158014204dc05300a7⟩, ⟨0x3617a9bd2009603981c007f037018609d04c82000f2068,32,0x1b805800900099015a025c0a1812a01f003a807b00e9020403dc07400e7026a04c809e80c5019002480648095024c03280ac00a1026e029805380ee⟩, ⟨0xdb387002000ff06e03501900c3050027413207903b8180090039,17,0xdc00d005700198060007601840a4006300c801a4092012201da01ac03680e1⟩, ⟨0x6c2c18609e04c82000f2048,52,0xca05ac04c8094026602cc0b5005002d2059c087811b022a046408c0117014005980ad0043019601200918092024a0498035808201b203ac0770049020403dc03680e101ec03a407400e7026a03c4099013d018a03200648158014204dc05300a7⟩, ⟨0x1b0bd6383581a80c3034012408a008,11,0x2880090077012a024807700fc01ee03a00738131⟩, ⟨0xd8583581a80c30340160092008,17,0x500040244006807e01440514093016d0022004007700fc01ee03a00738131⟩, ⟨0x6c2c18609904001e40ce049,47,0x27003e012c00f2021c03a0099015c050803f009601300290075012701ec03a407e0100020403dc07400e7026204d40788132018a037000b8092012a04980010009000805b809700c9027a03280ac00a1026e029805380ee⟩, ⟨0x36160c304c82000f2049,48,0x11403c004d008b011c01d4095007d0100025c03a009900ee024c051016f012a02480930002001200100b7012e024e03b8092012201da03f007f810201ee03a00738131026a03c4099013d018a03280648158014204dc05300a7⟩, ⟨0xdeb826410007d03c81d00ca06002e00e403a015,7,0x15802e806800dc00cc015802a⟩, ⟨0x6c2c18609904001e40d0065,66,0x23807201ba00d8030006a00aa0158019803f008000f8020808700dc01e003d002902e20108099809700ca026404981270248048807680ff020403dc09a8132027a031404900c9012a049804100ca01dc00f40240123024a01ac0640158014204dc05300a700da038407b00e901d0039c06c8049008805b00b800b4⟩, ⟨0xd85830c13208003c81a00a4019,60,0x17e0234085808e01b0038006a008f00d400bc031803b006200e40938124020004d406280cc02d804cc057009801d40290034806600c0018804c8096014405c804a80ca020403dc09e8092024c020807700c900d605c00640158014204dc05300a700da038407b00e901d0039c09100ed⟩, ⟨0xab01fc0ec06702c015c0a404f,3,0x1f003f808f⟩, ⟨0x6c2c18609904001e40d0045,75,0x8002f800a0016026c038008c005a01f00a1800e0228042c000808d000c02fc098008e02e8037806e0068006605cc03c80ed024e03e8080013501e204c806280cc02d802480240123024a01ac03680e101b2012409980ae0130032407500f601d202900330099012c02880b90095024c02080b800c8019405600508137014c029c077010201ee03a0073813d⟩]
def os : List (Nat × Nat) := [(331,0xd8583fc1b00c304c82000f2049), (332,0x1b0bd4d83501980c303401700b0049), (333,0x6c2c1b00c304c82000f2049), (334,0x3617a9a07e83601a80c304c82000f2068), (335,0x1b67d4d07002000ff04c81e4072019), (336,0x1b0bd4d03601a80c304c82000f2068), (337,0x6c2f5361c006c030c17c09e04c82000f20740328154072019), (338,0x3617a9b0e003601860be04f026410007d03c81a00ca055), (339,0x1b0b07f83601a80c304c82000f2068), (340,0xdb383601a00c304f0270132048), (341,0xd8583601a80c304c82000f2068), (342,0x3617a4011683a01be0c304f8264100079038015c0aa028), (343,0x6c2c1b00d40618264100079), (344,0x36160d80618264100079), (345,0x36160c304c82000fa079034817009a048), (346,0xd85837418609d04c82000f2048), (347,0x6f5f6cf9e7cdd09702000ff06e03641900b7050027413208003c81a00c0055028012007200e), (348,0xdb384001fe0dc06a03201860b705a82b414009d04c81e4090039), (349,0x6c2c1be0c304e826410007903a01a009001f), (350,0x2000fd07a03c41b80bc056828013a094), (351,0x36160df061827413208003c81a009001f), (352,0x1b67d2004001e20dc06182b414009d04c81e40ea055), (353,0x258074037016a0ad054828013a099), (354,0x6c2c1e20df06e030c1780a004e82500f2069), (355,0x1b0b11603c41860b805482200f2069), (356,0x6c2c3e00f106f830c0f2069), (357,0x36160df06182f013a09904001e40d2048), (358,0x1b0b06f830c13a09904001e409001f), (359,0xd8587c018609904001e40d2048), (360,0xd8587001fe0c806182741000790340154090029), (361,0x36161c0061827413208003c81a0090029), (362,0x3617a9bd2009603981c007f037018609d04c82000f2068), (363,0xdb387002000ff06e03501900c3050027413207903b8180090039), (364,0x6c2c18609e04c82000f2048), (365,0x1b0bd6383581a80c3034012408a008), (366,0xd8583581a80c30340160092008), (367,0x6c2c18609904001e40ce049), (368,0x36160c304c82000f2049), (369,0xdeb826410007d03c81d00ca06002e00e403a015), (370,0x6c2c18609904001e40d0065), (371,0xd85830c13208003c81a00a4019), (372,0xab01fc0ec06702c015c0a404f), (373,0x6c2c18609904001e40d0045)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 331 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x29a94c4a1c502266932c98c4c426092c093248b24391a87da3e81f20f887c03cb1d90eb47363981bc8dcc6d836b1b38cec65831b1868c005f22ea16f0b705662ab14689e44e6272138899c4ba25810787e43ea1f40ea870437815f0ab854829c0650218050026003 else (if page<2 then 0x56a2b35590ac45612afd574ab45562a9d53ca95529a919486a2550ba82d40898c4b425712b695249c24dd26c90c48223991ba8d14191f94fc47d93eb9f2cf727b43d81eacf4c72c3939c94e246f436b1ac8cd864832398b0c105f82f19738b385842b01520a7853a else 0x7e1be65f2cf897c43e01ee2f5b7ad3cbde24ef8736b999cc0e4571bb8c5c38dfd6fcb7c5bdcdd16d5b655b20d7b6ad34fd9fecee676b3ad9d0ca76523281906c8263eb1e98e0c6b634b1758aebfd5fbafad7aabb95d92eb9728b905c2ae056feb4b5862bb15baad8)) else (if page<4 then 0xa16507e83140b9fc4f2e7233889ad4d6669d32298c4c466052f9975c9ea4f327893bc9da4eb274939c9ae4c724b91fc8f646b1eb8ee46e23671a58a5c4ce22b0e4871437e1bb0d586242fe1750b985c42de16d0af852428213d09b84b41fe0ed048804c00dfc6fc4 else (if page<5 then 0xc8564072018ffc7f63af1b78bfc58dffefd17d9beb5f0ef817bbbdcdec2ecf74eb85dc12da16b9ac5d626b0f586ac2d612b03563aa4d51aa89543aa15502a5952aa9453ee9f14f7a7853ba9d94eba6f53769b94daa6cd3069494a3a50d24a92348ba43d1ea8cb433 else 0x64a725191bc8d646322f915c8a643b21990b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5525 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5525 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5525 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5525 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 40, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 296) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg296 : ∀ k : Fin 1, 5775 ≤ seedRef (296+k.val) ∧ seedRef (296+k.val) < 5825 ∧ seedMask (296+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (296+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 296 ≤ i) (hi : i < 297) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg296 ⟨i-296,by omega⟩
  rw [show 296+(i-296)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5775+(i-5775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg297 : ∀ k : Fin 2, 5825 ≤ seedRef (297+k.val) ∧ seedRef (297+k.val) < 5898 ∧ seedMask (297+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (297+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 297 ≤ i) (hi : i < 299) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg297 ⟨i-297,by omega⟩
  rw [show 297+(i-297)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg299 : ∀ k : Fin 1, 5898 ≤ seedRef (299+k.val) ∧ seedRef (299+k.val) < 5952 ∧ seedMask (299+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (299+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 299 ≤ i) (hi : i < 300) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg299 ⟨i-299,by omega⟩
  rw [show 299+(i-299)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg300 : ∀ k : Fin 2, 5952 ≤ seedRef (300+k.val) ∧ seedRef (300+k.val) < 6001 ∧ seedMask (300+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (300+k.val)-5952) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 300 ≤ i) (hi : i < 302) : 5952 ≤ seedRef (i) ∧ seedRef (i) < 6001 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5952) := by
  have h := origin9Pg300 ⟨i-300,by omega⟩
  rw [show 300+(i-300)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5952 ≤ i) (hi : i < 6001) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5952) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5952+(i-5952)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-5952) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg302 : ∀ k : Fin 5, 6044 ≤ seedRef (302+k.val) ∧ seedRef (302+k.val) < 6094 ∧ seedMask (302+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (302+k.val)-6044) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 302 ≤ i) (hi : i < 307) : 6044 ≤ seedRef (i) ∧ seedRef (i) < 6094 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6044) := by
  have h := origin11Pg302 ⟨i-302,by omega⟩
  rw [show 302+(i-302)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6044 ≤ i) (hi : i < 6094) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-6044) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6044+(i-6044)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-6044) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg307 : ∀ k : Fin 4, 6094 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 6145 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (307+k.val)-6094) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 311) : 6094 ≤ seedRef (i) ∧ seedRef (i) < 6145 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6094) := by
  have h := origin12Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6094 ≤ i) (hi : i < 6145) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-6094) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6094+(i-6094)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt12 (i-6094) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg311 : ∀ k : Fin 2, 6299 ≤ seedRef (311+k.val) ∧ seedRef (311+k.val) < 6341 ∧ seedMask (311+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (311+k.val)-6299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 311 ≤ i) (hi : i < 313) : 6299 ≤ seedRef (i) ∧ seedRef (i) < 6341 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-6299) := by
  have h := origin16Pg311 ⟨i-311,by omega⟩
  rw [show 311+(i-311)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 6299 ≤ i) (hi : i < 6341) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh16) (i-6299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited17 i (by omega)]
  simpa only [show 6299+(i-6299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt16 (i-6299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg313 : ∀ k : Fin 2, 6341 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 6391 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (313+k.val)-6341) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 315) : 6341 ≤ seedRef (i) ∧ seedRef (i) < 6391 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh17) (seedRef (i)-6341) := by
  have h := origin17Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 6341 ≤ i) (hi : i < 6391) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh17) (i-6341) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited18 i (by omega)]
  simpa only [show 6341+(i-6341)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt17 (i-6341) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Pg315 : ∀ k : Fin 16, 6391 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 6442 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh18) (seedRef (315+k.val)-6391) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 331) : 6391 ≤ seedRef (i) ∧ seedRef (i) < 6442 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh18) (seedRef (i)-6391) := by
  have h := origin18Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Lift (i : Nat) (hl : 6391 ≤ i) (hi : i < 6442) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh18) (i-6391) := by
  simpa only [show 6391+(i-6391)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt18 (i-6391) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6442, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State18) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs302 : i < 302
  · by_cases hs297 : i < 297
    · by_cases hs296 : i < 296
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs299 : i < 299
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs300 : i < 300
        · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin8Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin9Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs311 : i < 311
    · by_cases hs307 : i < 307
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
    · by_cases hs313 : i < 313
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs315 : i < 315
        · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin17Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin18Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin18Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh19) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh19]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State19]
  by_cases h : i<6442
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6442 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6442) hj
    change Sat f (wantedMask (i-6442))
    rw [q]
    exact outGood f good _ hj
