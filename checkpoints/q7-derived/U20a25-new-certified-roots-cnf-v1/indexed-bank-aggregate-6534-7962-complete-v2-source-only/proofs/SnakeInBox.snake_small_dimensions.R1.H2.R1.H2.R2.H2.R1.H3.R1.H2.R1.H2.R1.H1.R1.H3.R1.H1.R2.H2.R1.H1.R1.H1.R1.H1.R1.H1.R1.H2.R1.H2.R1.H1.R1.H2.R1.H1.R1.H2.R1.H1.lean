import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6520114004, 0xe005, 0x82408802400a0030010005, 0x34012005, 0x248044012005, 0x248064012005, 0x94012005, 0x2480a4012005, 0x114012005, 0x6402a005, 0x7402a005, 0x15402a005, 0xa404a005, 0x19404a005, 0x4a00ce04901c00dc052005, 0x26812408a005, 0x2a812408a005, 0x32812408a005, 0x28c06602b013808e006, 0x112831814c096047022010e006, 0x4a00d003801800a4048008, 0x5200d00580248118088008, 0x5200d00580280124088008, 0x28812408e009, 0x112009, 0x40a06a01d00b805800a, 0x14a02d013809600a, 0xa603300b8050026812808800c, 0xa603300d8050026812808800c, 0x11a00d, 0x5400e00600288138098010, 0x19d012586401c20cd0580280110010, 0x65d8120010, 0x1880b4052011, 0x1880bc052011, 0x288134092011, 0x28813c092011, 0x388144092011, 0x122011, 0x41207202d01580a8012, 0x43007202d01580a8012, 0x32ec013, 0x8240e805c02c0154088014, 0x8600ec05e02c015c08c016, 0x2b807c032017, 0x2b80dc03e017, 0x19a20cc03601700a004e824410e018, 0x19a2125835c12e018, 0x6688130018, 0xe406e019, 0x1e4072019, 0x668813801c, 0x92c03e01d, 0x3081740aa01d, 0x674013c01e, 0x8500e806c0340194088024, 0xea025, 0xe406e029, 0x162031, 0x4ce036, 0x104072037, 0x1e4072037, 0x3c81dc0ae037, 0x3f81dc0ae037, 0x3c81dc0ce037, 0x5e01000790328160092038, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x1e4082039, 0x674049603b, 0x494040, 0x28812408e045, 0x288134092045, 0x18a045, 0x2b813c092047, 0x33813c092047, 0x33815c092047, 0x18e047, 0xd4e69b4190048, 0x28813c09a049, 0x30814409a049, 0x38814409a049, 0x30814409e049, 0x38814409e049, 0x3881840a2049, 0xe603b01a00cd065031011804c, 0xe603b01b80d0066832811804c, 0xe603b01b80d0066832818804c, 0xd646a6c19804c, 0x27e133092c1f404c, 0x3081740aa04d, 0x3e81b40ba04d, 0x3881b40ca04d, 0x6e833411a04d, 0x92819a04d, 0xe703b81a00cf065031811c04e, 0xe703b81bc0d0067832811c04e, 0xd646a6c19c04e, 0x4fe04e, 0x9f819e04f, 0x1a2051, 0xd7a6b1c1a8054, 0x3e81840ba055, 0x1d40ba055, 0x1d40ca055, 0x1e40ea055, 0x1aa055, 0xd7a6b1c1ac056, 0x5e0100079034019c0c2057, 0x3f81dc0ce057, 0xd916bd41b405a, 0x1ba05d, 0x1be05f, 0x1e00cd04001c20da06c033c19a0ba050026c114060, 0xd916b1c1c0060, 0x998494060, 0x70837c1b2061, 0x21103901a80cc064, 0x36a1b2107303900cc064, 0x3e81c40da065, 0x1d606b, 0xdbe6c841e0070, 0xdbe6d3c1e0070, 0x1e2071, 0xdd56df41e4072, 0x6eab592072, 0x6ea3642072, 0x6eab646072, 0x6eab58e073, 0x1f40f2075, 0xdd56c841f0078, 0xdeb6ea41f807c, 0xdeb6ea41fc07e, 0x202081, 0x6520114086, 0x33a024b0c803c419a0b00500244110087, 0xc8038419e0b00500244110087, 0x66016e0a004c8250110087, 0x6a01d00b70548290110087, 0x23c112087, 0x4c8244112087, 0x548244112087, 0x31c112087, 0x6401a00b00500244118087, 0x67824411e087, 0x29c11e087, 0x6601b00b80500264128087, 0x4f826412e087, 0x5b826412e087, 0x5b827c12e087, 0x31c12e087, 0x5b82a414e087, 0x6b833c18e087, 0x6401a00a00488238118088, 0x64019a0b0050024411c088, 0x6401a00b0050024411c088, 0x6601b00b80500264128088, 0x3300d8050026412c088, 0x3500e805802a414c088, 0x5882a4122089, 0x1d608b, 0x66827412208d, 0x18c06602b013808d, 0xe703b81bc0d0067832818c08e, 0xce80284132091, 0x708304142091, 0x6082c4152091, 0x7882c4152091, 0x3e00f10758384182091, 0x70834419e091, 0x65db292092, 0x354132095, 0x14a095, 0x35418a095, 0x2e4152099, 0x2e416e099, 0x304172099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0x8741f40de06e036c19409a, 0x49609a, 0x3340da05d027813809b, 0x70837c19e09f, 0x7482c41520a7, 0x7a01e00e907303901900a8, 0x7a01f00e907303901900a8, 0x7883041620a9, 0x7883a41620a9, 0x2e416e0a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x7c02000f107703b01a00b0, 0x4ce0b6, 0x7c83dc1ae0b7, 0x1d60bb, 0x4940c0, 0x8083c41c20c1, 0x1c407203501900c5, 0x3641aa0c5, 0x7a01f00f007483981c80c8, 0x1d60cb, 0x27e133092c1f40cc, 0x7083741aa0cd, 0x7083741b60cd, 0x4fe0ce, 0x70837c1ae0cf, 0x70837c1b60cf, 0x7f83841be0cf, 0x7c02000f107703b01d00d0, 0x1b22d6383681ac0d4, 0x1b60d5, 0x3f010007c83d81d00d8, 0x3645ac707c83841b40d9, 0x8083e41d20d9, 0x67404960db, 0x3f810007e83e81d80dc, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083f41f20e1, 0xda76c841cc0e4, 0x1d60e5, 0x1d60e7, 0x8083e41e20e9, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3a20eb, 0x347c0eb, 0x34d80eb, 0x408119, 0x410119, 0x420119, 0x42a119, 0x432119, 0x37ae119, 0x422129, 0x40a147, 0x422149, 0x40a14b, 0x41214d, 0x422151, 0x428179, 0x46218d, 0x452191, 0x462191, 0x440199, 0x450199, 0x462199, 0x46219b, 0x4621a9, 0x4421c5, 0x44a1c5, 0x45a1c5, 0x4601c5, 0x4381cd, 0x4421cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x45a1cf, 0x4601cf, 0x45a1e1, 0x44a1e9, 0x4521e9, 0x4581e9, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x44a1f9, 0x4421fd, 0x4501fd, 0x4581fd, 0x4fe24a, 0x4fe267, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x3535a6d, 0x3755a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x36f9b51, 0x37adbab, 0x7e02000f907403841aa0b8, 0x19a404e026002a005, 0x6eab58e093, 0x8600e805c02c0154088005, 0x1a6ed1f8300174040, 0x11883a01700b0054829012408a, 0x1c406a032018a0a5, 0x1cc07603841b60d0066831013604c, 0xa401c40d0058026812408c005, 0x5200d0058028012408c005, 0x7083701ae0d004f8264110060, 0x32210007903c41a00ba05802a4110087, 0x34dc0ba05702b0150028, 0x25006802080a4022005, 0x13f07381dc0d0067832818c08e, 0x1a6e05d02b815800b, 0x66882320eb068832012206802d016009e005, 0x11907883ac1a009103401680b004f0268124024005, 0x3f41e20eb070834019a0b0, 0x5200d00580278124088008, 0x66882320f107583a41c20d0048821c0fa06802c0124012005, 0x19d0cd10384142091, 0x8c83c41d60b104881a0092005, 0x66884fc11907883ac1d20d0048821c0d005a02c013c092005, 0x1fa0eb06e034019a0a004e826412204c, 0xe683f41e00eb07483841b80c8]
def ts : List Step := [⟨0xcd104641d60e9067032012208703401680b0005,69,0xdd0194036808681170200032002b813e00e400d4019813d014800c002c008300de001402e0077025004e0035003700d00034008802700ec0128025812e00a601e809e013500c2033c07100e50196037806f80e00052046807500ec01da03c4075807f01cc047c03f0122024601f0072004e024201f40400120023c03a009200ee⟩, ⟨0x2320eb02e01680b004f024811c024005,21,0x12800d0004401380760094012c06f80e0024403a8076812300f80390040012401dc048008f00e8⟩, ⟨0x19a20e784641d60e90680330190091047021c0d00580280134094005,55,0x36001700ca01b4028805380830132026c02d806f014802b800d801c006004c40018005000e006000b00bf0180031406f80e001c4039407980ea01e203ac073011f00fc0488007804e024201f40400120023c03a009200ee01f603e007b01090216041c08a8106⟩, ⟨0xcd1073c2320eb074834019e0cc064024410e06802c0134094005,38,0x5d00db011a0308044013a027601c803c805000a20504089010b01f00420083810901be038007100e3024401f0072007f01cc047c027012100fa0200090011e01d004900770090⟩, ⟨0x334411907583a41a00c7048823810e06802c0134092005,36,0x1b804c0041809b027204e809880720276001c0280079002a04b8096808e009a02fc06000c501e203ac03e00e400fe039808f807e01000490077012202400478074000f⟩, ⟨0xcd107c03d019008c83ac1d20d00668320122087034014409a005,32,0x174036c04680c2003e04e809d807200f20140028802601be038007100e3024401f0072007f01cc047c027012100fa0200090011e01d00490077005e⟩, ⟨0x66884fc11907583a41a00cf064024410e06802c0134094005,49,0x93016c004c05080b80132026c0520030026200140038018002c051006c80b500bc044808580fc01f005080840107021204cc0a1800f017e030006280e30196000407880eb01cc047c027012100fa0200090011e01d004900770090⟩, ⟨0x194813f089433419008c83ac1d20d006403181620a004882380d004c,36,0x12a030c05b005901b202d40508013018c026405c00a6013e02e409d80c501be038007280860002000005000e6023e0138090805800fa0200090011e01d00490077010b⟩, ⟨0x194813f08943e019a0c804641d60e9068032018c0a004882380d004c,22,0x7080c2017402e4046809a028c037c07000e201c60218050005800fa0200090011e01d00490077010b⟩, ⟨0x8c84041e20eb07481a00c205a02c0124032012,22,0x14006c00d201d4021804100640208070808500f0048807580ed01ea03b0040012401dc048008f00e8⟩, ⟨0x4640e406a03401680b00500248048010005,10,0x26002800ea00400088016025c03b407880eb⟩, ⟨0xf884641d60e9068032012208903401800b4058,52,0xe202d402c00d701c2034408c0136017402e4051813300be023404700c501be038007180cb00520138090807d027401c803f8080012004fc00000860154046808d80e6023e049c090011e01d0049007700a001f8044c082810e021604400850112⟩, ⟨0x7c42320eb074832012206803001680b0051,57,0xb6016a028406880b7018c016003000a600a2014c05c807a0276026404d814a0216041407e00f80220043808980c501c6032c06f012201be038003e00e4009c048403e8064027401c803f8080012004fc00000860154046808d80e6023e049c090011e01d0049007700a0⟩, ⟨0x1ac7ce807382320ee070833c19408e03501a00b40580270124032005,33,0x6d005601d4016001100d600540370084006c013406880d2016e0340038005f00c003b407880eb00fc048803f806402920014014811a0236020009200ee⟩, ⟨0x4641d60e9070832016209103401680b0019,64,0x19a035002b80d90092031800a80a60130013405c81460206042c07e00f8020c041c084814c00b00188028805300f404ec07880eb01c4038c06580de0244037c070007c01c801fc0320149000a0138090807d0052020003c013a012004fc00000860154046808d80e6023e049c090011e01d0049007700a0⟩, ⟨0xe784641d60e906402440d006002d01600a204e,53,0xb3013a00c00a6809b01940258047007b028e00780a2801a00c403c807480f401d6037c0700134018a030005f8064004c04e8039007f0100052c048013f00000218055011a0236039808f812702400478074012401dc028007d80f801f804240858107⟩, ⟨0x73c2320eb074832012206803001680b0051,48,0x174023406d8087018404ec03c80580230014c0278063029c042c07c01070212037c07000e201c6048803e00e4009c048403e8064027401c803f8080027e021800000aa0234049c090011e01d0028008d80e6023e0490077014b⟩, ⟨0x3e0119075838412206802c014409e049,42,0x21808100880208041812901b6021409b80a8018404ec03c805800a6013c07a80ec018a038807180e700fc048803e807c0100039000000aa0234046c073011f024e048008f00e8024803b80500064⟩, ⟨0x2320eb074832012206803001680b0051,75,0xd00630033014c028405c809b00ac043007b810301f403e404e80b1019a01ec01b00d4003c016004b008e01a202dc0680030028a017c030014c003401880a8014f0120052c09f813a004c03c807480f401d601e006f80e001c4038c0658134018a030005f8000010c02a808d011b01cc047c09380a0009c048403e807200fe020009200ee024004780740064⟩, ⟨0x4fc11907883ac1d20b10340130022008,29,0x3b00b200e40230014001804c809880bc007403bc07580bf0180031407280000154046808d80e6023e049c090011e01d0049007700a0⟩, ⟨0x13f04641d606802600a4022008,33,0x190042008800a0039007601640228046001804c807480ef01d601e00728134018a030005f80000154046808d80e6023e049c090011e01d0049007700a0⟩, ⟨0x11903c81d00e406802d016009c04901b8048010005,16,0x2a00400090027008000f8021003d01d403c007480f101d603d40760001⟩, ⟨0x11907583a419006803001680b0051,50,0x2c8073007605500408082017c04c40a98083026e054803c806200b000940120023000800800a880bf01800314072802900fc048803e00e4000002a808d011b01cc047c09380a0009c048403e807200fe020009200ee024004780740064⟩, ⟨0x27e13303e80c004c,2,0x2c8073⟩, ⟨0x1af4d6384641f40f107703b01d00e106803340f206802d016009c04901b8048010005,16,0x222045806980da01b803340418065010201a40aa007e010004900770122⟩, ⟨0x358e11907d03c41dc0ec07403841b40d006682e016e06802d016009c04901b8048010005,17,0xc401a8035809281140220034c06b80db0104055c037012200fe020009200ee⟩, ⟨0x2320eb06401a00c005a02c014409c011,64,0x25804ac08180ff016804a80878110021c044c06980bb018e031806880ce01b203540ac00bd018600ec0ab013100f2054c02c00250046001005f80c0018a038807180e501960488014807c01c80000055011a0236039808f812701400138090807200fe01900aa806200c201f40400120024803b808f00e8⟩, ⟨0xda86c842320ee07603981c80dc06a833c19a0ca05c028012208702b814409c04c024811c010005,27,0x49800100920142007406480ad00ac015c08180fb001a0418084807600be0130023804d01d4047008e811f024803b80320090⟩, ⟨0x36a1ac7ce804641dc0ec07303901c20d506783341940b8048821c0d406802d01600a204e0260124010005,29,0x92016202ac018014c020a03ec081010400ae012400a815a01e203ac091006402740240066802800d4020009200ee0052046808d80ed⟩, ⟨0x3645ac710483b81d80e406d03501a00cf066832819008e04381680b004e0260124010005,19,0xe0001002a003a01bc02a80570190040c07f8106020e017c04c000b00200350032806e⟩, ⟨0x11907583841900b804881a00b40580288138098008,44,0xae032008180ff020c041c03000d1019c05700ad80ea00f0037c07000e201c6032c03f8000024601f0072004e024201900480061010c02a808d011b01cc047c09380a000b001f40400120023c03a009200ee⟩, ⟨0x11883a016e0a90500264110087,5,0xac0114022407e80fb⟩, ⟨0x358f9d013384641dc0e8070833c1940ba05702b014008e04381680b00510270124012005,33,0x2b007e00b4035806e010800d806880d2016e03400380060021205780180131002e0014003801801da047c08d807e024401fc040012401dc019001d80c3⟩, ⟨0x1ce08c83ac1c20c805b82440d005a02c014409c008,34,0x24015d002a02bc026803000be053007880eb00f0038c0658000009c0484032009000c201f404000860154046808d80e6023e049c090011e01d0049007700a0⟩, ⟨0x23108c83ac1d00d005b828013209104701a006e008,28,0x2800e4006003a0262026c0af008c01de03ac05f80c0018a000004300aa0234046c073011f024e048008f00e8024803b805000f8⟩, ⟨0x36a1b210c804641cc0e4068028012208703401240700370148050010005,12,0x40074008808f00ec00e80070014001803a807780eb⟩, ⟨0x13384641d60e8070832012206802d01600a204e,53,0x7a00a204ec0ae809b017a0234098816200620024018016101f004240b0015f018600ec05f80c0018a038c06580de0244037c0700000024601f0072004e0242019009d009000c201f404000860154046808d80e6023e049c090011e01d0049007700a0⟩, ⟨0x11907583200d006002d01600a204e,48,0x11c017c04d810501f0043808980c1027601e4028815602c6024009d002002b2018403100e201c60394065812200f8039000000860154046808d80e6023e049c050004e024201f4039007f010004900770120023c03a00320155⟩, ⟨0x19d0133073833419007d03b81c20d006683281740b00438180098010,17,0xa3016e023804580b6019e007c06c80b502ac01cc050808f0274008008d011b⟩, ⟨0xda86c8734419008c83981c80d005d02b81580a0048822410e06802480dc028005,10,0xb10031026200c0046808c0030047c09200ee⟩, ⟨0x8c83ac19006803001680b0051,66,0xb10007026200f004f00460122007c04d81660076059400500330142023c08280fd01f803e008701130276054009d007900b00080029804f004805900aa8064017e030006280df01c0038c07280cb0244000004300aa0234046c073011f024e0280091807c01c80138090807d00e401fc040012401dc048008f00e8⟩, ⟨0x1ac8d4d87301d80dc068032818804c,2,0x2b8058⟩, ⟨0x2320eb06803381900b703401800b4058,70,0x3d005c026c05a0064003700d40410080806700de009c03b015e02800128025813f00c203a807600e20196037809100df01c00218091807c01c804b807880eb003000200030131000e030006280bf0060001409d0020000805240b3802900f00138090807d000002a809380a00234046c073011f00e401fc040012401dc048008f00e8⟩, ⟨0x26708c83ac1a00c803401800b4058,49,0x1070026017c048006302d2038c0658001009a04b807880eb003000800020119012e04c400380c0018a02fc04a00c3010c00c0002814902ce00a403c004e024201f40400000015404680938120023c03a0050011b01cc047c09200ee⟩, ⟨0x8c83ac1a20c803401800b4058,28,0xc204d4054807200fe0080002014902ce00a403c004e024201f404000000154049c090011e01d0028008d011b01cc047c09200ee⟩, ⟨0x3645ac8d4d89981f40ee06d03401940c605d0280132091044021c0c004e,23,0x2c406a009d025e024c05b00a100ba026407e00f801f6042402f809001980558030806200e4048005a8073⟩, ⟨0x4641d60c803401800b4058,77,0x7a00b804d80b400c8020603f807c809d006e02c8017806a00ce01bc035802700ec0500025004b02d801b806c807302d405ac09d0030004000180040005000800600268149025c059c03900ea01d803c40758078018a038807180e5019600a406f012201be038003f8000010c02a808d011b01cc047c09380a0024601f0072004e024201f40400120023c049007700e8⟩, ⟨0x2320eb06802440d006102d016009e049,39,0x4f402c00330106029002d003500cc00c00378027000a05000250149025c014807500f101d601e0014807e024401f404000000154046808d80e6023e049c090011e01d0049007700a0⟩, ⟨0x3591a9b0e783b01c80dc06803281900b8050026411004c,11,0x27006480ad019005a008180ff01f604180838109⟩, ⟨0x36f9ac80a403ac1c20dc0680320182099048821c0d006102c0138098005,28,0x150044403c80fa00a802740970074012c0134030005f02de02c004600df01c4038c065812202400138090809000c2047807400a5⟩]
def os : List (Nat × Nat) := [(319,0xcd104641d60e9067032012208703401680b0005), (320,0x2320eb02e01680b004f024811c024005), (321,0x19a20e784641d60e90680330190091047021c0d00580280134094005), (322,0xcd1073c2320eb074834019e0cc064024410e06802c0134094005), (323,0x334411907583a41a00c7048823810e06802c0134092005), (324,0xcd107c03d019008c83ac1d20d00668320122087034014409a005), (325,0x66884fc11907583a41a00cf064024410e06802c0134094005), (326,0x194813f089433419008c83ac1d20d006403181620a004882380d004c), (327,0x194813f08943e019a0c804641d60e9068032018c0a004882380d004c), (328,0x8c84041e20eb07481a00c205a02c0124032012), (329,0x4640e406a03401680b00500248048010005), (330,0xf884641d60e9068032012208903401800b4058), (331,0x7c42320eb074832012206803001680b0051), (332,0x1ac7ce807382320ee070833c19408e03501a00b40580270124032005), (333,0x4641d60e9070832016209103401680b0019), (334,0xe784641d60e906402440d006002d01600a204e), (335,0x73c2320eb074832012206803001680b0051), (336,0x3e0119075838412206802c014409e049), (337,0x2320eb074832012206803001680b0051), (338,0x4fc11907883ac1d20b10340130022008), (339,0x13f04641d606802600a4022008), (340,0x11903c81d00e406802d016009c04901b8048010005), (341,0x11907583a419006803001680b0051), (342,0x27e13303e80c004c), (343,0x1af4d6384641f40f107703b01d00e106803340f206802d016009c04901b8048010005), (344,0x358e11907d03c41dc0ec07403841b40d006682e016e06802d016009c04901b8048010005), (345,0x2320eb06401a00c005a02c014409c011), (346,0xda86c842320ee07603981c80dc06a833c19a0ca05c028012208702b814409c04c024811c010005), (347,0x36a1ac7ce804641dc0ec07303901c20d506783341940b8048821c0d406802d01600a204e0260124010005), (348,0x3645ac710483b81d80e406d03501a00cf066832819008e04381680b004e0260124010005), (349,0x11907583841900b804881a00b40580288138098008), (350,0x11883a016e0a90500264110087), (351,0x358f9d013384641dc0e8070833c1940ba05702b014008e04381680b00510270124012005), (352,0x1ce08c83ac1c20c805b82440d005a02c014409c008), (353,0x23108c83ac1d00d005b828013209104701a006e008), (354,0x36a1b210c804641cc0e4068028012208703401240700370148050010005), (355,0x13384641d60e8070832012206802d01600a204e), (356,0x11907583200d006002d01600a204e), (357,0x19d0133073833419007d03b81c20d006683281740b00438180098010), (358,0xda86c8734419008c83981c80d005d02b81580a0048822410e06802480dc028005), (359,0x8c83ac19006803001680b0051), (360,0x1ac8d4d87301d80dc068032818804c), (361,0x2320eb06803381900b703401800b4058), (362,0x26708c83ac1a00c803401800b4058), (363,0x8c83ac1a20c803401800b4058), (364,0x3645ac8d4d89981f40ee06d03401940c605d0280132091044021c0c004e), (365,0x4641d60c803401800b4058), (366,0x2320eb06802440d006102d016009e049), (367,0x3591a9b0e783b01c80dc06803281900b8050026411004c), (368,0x36f9ac80a403ac1c20dc0680320182099048821c0d006102c0138098005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 319 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2c71634b0057f2be953c9744442180f1474e39c1cc0c746343051808bf05ae2ce1650a644fe27513889a04c025e12e893049623411888b43ae1af0d6861c2fe17d0bb054029c14206b83501640b105802a814c0a304102000fe048023011408804101f009004001f else 0x43d21e50f0875436a1990c88554081ff0ff07ed3ee9f60f8c7ba3d81e48ee87713b29d74eb67593ac1d5ce9873338e1c00dfa6fb37c1bbcdcc6e036f1b64da06cd3661b28d8e69734a1a4cd246913481a34d0467133719b4cd26543279890bc05b52d716b4b4e58f) else (if page<3 then 0x5ea2ed9746ba25d02e4171eb80599abb55d8ae656eab6d5b2ad35692b45530a94547a98d4aea4f523a919482a3a50527b13c49c74c825e12e096d4b3a5992c295a4a5a50127893a49ca4c523c91a48aa44920e906482a3ed1f28f647aa3391868bf45da26511a884 else (if page<4 then 0x76cbb61d7cea074d3a61d2ce8f746ba0dcb6e1e707381dc06dfa6eb36c9b62db06d7b6b5b58d706b7b5b5ad8d6b6b535a5ac2d596a7b521a7ed3d69e34a9a4ed1b68a344da02cf467333859becdd66c333d99acc66613281908c74632318d87ec2260c2fe57ecbee else 0x4c0e6053019804bf65f72f797b4bd65e926c923c3d6117055814c09a0490157fe3fd5fe6ff17f83f05f66f847bfbdbded8f6b7b53d9debcf5b7ad3d61eaaf547a3bd19e88f397983cbde5cf2d7963cade3af1c78dbc5ddf4ef977bbbd9deaef47783bbddb8edb))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3973 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3973 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3973 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3973 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 37, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3973 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 293) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg293 : ∀ k : Fin 7, 3973 ≤ seedRef (293+k.val) ∧ seedRef (293+k.val) < 4104 ∧ seedMask (293+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (293+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 293 ≤ i) (hi : i < 300) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg293 ⟨i-293,by omega⟩
  rw [show 293+(i-293)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 3973+(i-3973)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-3973) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg300 : ∀ k : Fin 6, 4104 ≤ seedRef (300+k.val) ∧ seedRef (300+k.val) < 4257 ∧ seedMask (300+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (300+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 300 ≤ i) (hi : i < 306) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg300 ⟨i-300,by omega⟩
  rw [show 300+(i-300)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg306 : ∀ k : Fin 1, 4340 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 4414 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (306+k.val)-4340) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 307) : 4340 ≤ seedRef (i) ∧ seedRef (i) < 4414 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4340) := by
  have h := origin4Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4340 ≤ i) (hi : i < 4414) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4340) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4340+(i-4340)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4340) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg307 : ∀ k : Fin 1, 4639 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 4701 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (307+k.val)-4639) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 308) : 4639 ≤ seedRef (i) ∧ seedRef (i) < 4701 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-4639) := by
  have h := origin8Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4639 ≤ i) (hi : i < 4701) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-4639) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 4639+(i-4639)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt8 (i-4639) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg308 : ∀ k : Fin 1, 4701 ≤ seedRef (308+k.val) ∧ seedRef (308+k.val) < 4755 ∧ seedMask (308+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (308+k.val)-4701) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 308 ≤ i) (hi : i < 309) : 4701 ≤ seedRef (i) ∧ seedRef (i) < 4755 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-4701) := by
  have h := origin9Pg308 ⟨i-308,by omega⟩
  rw [show 308+(i-308)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 4701 ≤ i) (hi : i < 4755) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (i-4701) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 4701+(i-4701)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt9 (i-4701) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg309 : ∀ k : Fin 10, 4806 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 4868 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (309+k.val)-4806) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 319) : 4806 ≤ seedRef (i) ∧ seedRef (i) < 4868 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-4806) := by
  have h := origin11Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 4806 ≤ i) (hi : i < 4868) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (i-4806) := by
  simpa only [show 4806+(i-4806)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt11 (i-4806) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4868, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs306 : i < 306
  · by_cases hs293 : i < 293
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs300 : i < 300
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
  · by_cases hs308 : i < 308
    · by_cases hs307 : i < 307
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs309 : i < 309
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh12]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State12]
  by_cases h : i<4868
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4868 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4868) hj
    change Sat f (wantedMask (i-4868))
    rw [q]
    exact outGood f good _ hj
