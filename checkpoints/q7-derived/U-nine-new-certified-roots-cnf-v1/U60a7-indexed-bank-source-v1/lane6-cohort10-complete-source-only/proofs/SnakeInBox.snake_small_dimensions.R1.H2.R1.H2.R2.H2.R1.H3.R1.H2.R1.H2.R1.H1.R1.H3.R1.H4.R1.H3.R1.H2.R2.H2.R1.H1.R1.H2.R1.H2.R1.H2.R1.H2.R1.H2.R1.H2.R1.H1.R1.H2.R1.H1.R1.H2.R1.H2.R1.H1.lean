import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x9402a006, 0x11404a006, 0x26812408a006, 0x2a812408a006, 0x32812408a006, 0x6f5c08c02600b0038010007, 0x2b806402e007, 0x9c02e007, 0x3380a404e007, 0x3380bc04e007, 0x27812408e007, 0x2b812408e007, 0x33812408e007, 0x10e007, 0x92009, 0xa200f, 0x5500e805c02c0154088014, 0x55810207f02c015c08c016, 0x1f106802e01600a2050022010c018, 0x26010c018, 0x384142018, 0x3c8104072019, 0x25c1240180072019, 0x259080024c072019, 0x46013008602b8124070020, 0x46013008602c0154070020, 0xa2021, 0x4a015006801800a404c024, 0x6f5c10207d0340194088024, 0x6f5c0ec06e034019c08c026, 0x19c08e027, 0x14e027, 0x35eba4105c01c4092028, 0x19e8054028810c028, 0x6a01d00b80548298148028, 0x4b2028, 0x1c4062029, 0x2900790308124088029, 0x6b242900d60320184092029, 0xd2081a4092029, 0x67a415c02e, 0x4ca034, 0x23009804301e40b0035, 0x5e00fa079033815c092038, 0x6f5f5ea0790388160092038, 0x23009804301e40ae038, 0x5e00fe07903a01a00b0038, 0x25c12401e40c0039, 0x172039, 0x2480e004001fa0c105c02800c0040, 0x36ce1c007903c41820b805782b4140040, 0x6904180040, 0x15005c00fe071034019c0a0041, 0x1b93d2082040e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x290058028012408c044, 0x29006802c012408c044, 0x29006702c0140092044, 0x29006802c0140092044, 0x5200d006702b8154092044, 0x2900710340160092044, 0x28812408e045, 0x328134092045, 0x328154092045, 0x36ce0f003f81940a0045, 0x1a40ca045, 0x18a045, 0x29006802c0140092046, 0x2900680308160092046, 0x33813c092047, 0x33815c092047, 0x1bc0ce047, 0x18e047, 0x14409a049, 0x29006702c015409a049, 0x290068032816009a049, 0x14409e049, 0xa4028810006803281600a0049, 0x1840a2049, 0x1c40a2049, 0x4c825812402b80a2049, 0x29007103381600ae049, 0x29006803381840ae049, 0xdebebd41e007103201840b0049, 0x6f5f5ea0f004001a00b0049, 0xd2081e40d2049, 0x192049, 0x2000f907883b81d80e8070836419e0cd06402b415008e04301c009c04c, 0xa804c825812402b809c04c, 0x45a0ee07603781b80cd063031009c04c, 0x3e210007603841b80cd04f82300c004c, 0x4001d80e106e036019a0c405002300c004c, 0x10007603841b00cd06202740c004c, 0x7301b80d0066831011604c, 0x7301d80dc068033411604c, 0x1a9d0e603c41b80d006202b411804c, 0xe603b01b80d0066831011804c, 0x8b41d80dc066831011804c, 0x353a1cc0e203b01c80d0065032011804c, 0x4420ec07203701a80d0066832011804c, 0x2000fd07a03b01aa0d0066831013a04c, 0x7301e20dc066831015a04c, 0xd4e87301ca0e106a834015a04c, 0x6a7419804c, 0x1a9d077839c0e004e, 0x2000ee07083701b00d7067828010e04e, 0x7381dc0de068033c11604e, 0xe703b81bc0d0067831811c04e, 0x88439c0ee06f035c1a00cf063028812404e, 0x5c01e007103701b00d0050, 0x5c01e007f03881b00d0050, 0x36ce0f003e81b80d0050, 0x1ac90f004001fa0e106781800ac054, 0x6b241a8054, 0x3c81d40ca055, 0x1aa055, 0x6b241ac056, 0x1ae057, 0x510218100058, 0xd7ae904190059, 0x1ba05d, 0xd7a83e41d00d506682e010e060, 0x1af5d1f87c42000d8068033410e060, 0x22d08003841b80d80680248114060, 0x22807083781ae0cd063026412c060, 0x1af5d1f87802000f90678334132060, 0x7801c20de06a8334132060, 0xf004001fa0e106a8340132060, 0x36ce1e008003c81c20d806a834013e060, 0x1af5d1f87802000d80678334140060, 0xf003f41f20e106c0334140060, 0xd7a87802000d706a8340140060, 0xf004001c20de06a8340140060, 0xf004001c20de06e0340140060, 0xf004001c20dc06b835419e060, 0x7802000e106f03701b0060, 0x36ce0f204081c80e2061, 0xd208300102061, 0xd7a83c0102061, 0x9601c2061, 0x69040cc064, 0x6bd40cc064, 0x6bd41c8064, 0x1af507f03e41ea064, 0xce065, 0x1d40d2065, 0x1ca065, 0x6bd41cc065, 0x6bd41cc066, 0x1ce067, 0xd2083200e2069, 0x1d2069, 0x1da06d, 0x2040fe06f, 0x1b670f804001d00e5068033c0e4070, 0x2000f107283401700ad0548298110070, 0xfd07883a01c20de06c02f4140070, 0xdb387c02000fd0728340152070, 0xf804001fe0f10738340152070, 0x35eba41d1f87c02000f9078834015a070, 0x1f008003f41e20ee0738340160070, 0x6d9c162070, 0x2000f907a03c41d80e806c0340170070, 0xdb387c02000f2074033c19a070, 0x6d9c4b01f0080039c19a070, 0x7c02000f107703941a0070, 0x6d9c3e010007603a01a0070, 0x7c02000f107703b01a0070, 0x1af507e83e41d2070, 0xd63e9041e0070, 0x6d9c1e0070, 0x542070, 0xd7a83e0102071, 0xa801e2071, 0x3482073, 0x2040fa075, 0x2040fe077, 0x1b0bd2083e01e4078, 0x6d9c1f0078, 0x6bd41fe07c, 0x6bd41fc07e, 0xd7a83e01e0081, 0x202081, 0x11683401600a20500248110086, 0x21d0510248114086, 0x11083d01b80d806a8288114086, 0x110828813a086, 0x10e828813e086, 0x38c0e606b032018e086, 0x8a418c0a604b0238110087, 0x970112087, 0x116087, 0x33c11e087, 0x126087, 0x6b827c12e087, 0x1108278138087, 0x43a0e106b82f813e087, 0x12c02e0152087, 0x73833c18e087, 0x8c41a00b00500238118088, 0x11a089, 0x11e089, 0x1c407a836418a089, 0x21d04f027012408a, 0x22104f027012408a, 0x22d070828412408a, 0x231070828412408a, 0x11a08b, 0x19608b, 0x33413a08d, 0x14208d, 0x33415a08d, 0x14208f, 0x33c15e08f, 0x67832c18e08f, 0x12a093, 0x12e093, 0x3a80dc06c0354188093, 0x7501ca0e106c035419a093, 0x1a6093, 0x10007e83d01e20dc056828013a094, 0x8b41e80f206e0354188094, 0x6c835418a095, 0x7581bc0d806b834818c096, 0x7583a40ff073835c19e096, 0x7581ec0de06c035c1a4096, 0x492098, 0x6bd4142099, 0x7083641ae099, 0x3780c005e82d015809c, 0x7e82f415a09d, 0x38414209f, 0x70837c19e09f, 0xf004001c20de06e03601a00a0, 0x3841820a1, 0x7083741b20a1, 0x9241b20a1, 0x43a0f207503981c80a2, 0x4420fd07c83d41cc0a2, 0x34820a3, 0x8841e80ec07403941880a4, 0x8b01e80ec07403941880a4, 0x5a82b41520a5, 0x5e82e416a0a5, 0x9641720a5, 0x7782fc15e0a7, 0x39c18e0a7, 0x4b20a8, 0x6bd45401f008003c419a0a9, 0xd7a83c41d20a9, 0x4ba0ac, 0x7e830417a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x3dc0fe07803bc1cc0ae, 0x7883bc19e0af, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0xd7a87e02000f907403841aa0b8, 0x7e02000f907b03d01d00b8, 0x11404001fa0ec07283841aa0bc, 0x8842000fd07a03b01b80bc, 0x8a02000fd07a03b01b80bc, 0x8b02000fd07a03b01b80bc, 0x9601fa0f907a03b01d00e106e03601a00c1, 0x1c407203501900c5, 0x72835419a0c5, 0x3a41ca0c5, 0x73835c19e0c7, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0xa803e010007e83c41d00cd, 0x7e83c41da0cd, 0x3841a20cf, 0x3c41a20cf, 0x12c07802000fd070835c1aa0cf, 0x70837c1ae0cf, 0x7f83841be0cf, 0x7883bc1ce0cf, 0x7f83bc1ce0cf, 0x7f83c41de0cf, 0x7481a80d3, 0x7083641ae0d5, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7e83d41ca0d5, 0x7e83e41ea0d5, 0x7c83841b20d7, 0x7f83e41ee0d7, 0x1b6708083c81e20e1, 0x6bd41cc0e4, 0x1ce0e5, 0x3d41d20e5, 0x7e83c41da0e5, 0x7e83e41ea0e5, 0x3bc1d20e7, 0x7f83e41ee0e7, 0xd7a83e41e20e9, 0x35ea0eb, 0x5420f0, 0x1b6708083e41e40f1, 0x35ea0f3, 0x6bd41fc0fc, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae149, 0x37ae155, 0x37ae157, 0x37ae171, 0x37ae179, 0x4621a9, 0x4581bd, 0x4621c1, 0x4421c5, 0x43a1c7, 0x4421cb, 0x4381cd, 0x4421cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4521cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4521ef, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4501f9, 0xa804b8258, 0x542259, 0x34839e6, 0x34259e7, 0x347da13, 0x3535a41, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3725b0b, 0x34820d406603200d0058, 0x34820d406401c40d0006, 0x10007f83e41e20e706c0340170070, 0x69041f20d90430180070020, 0x6002180f2039, 0x5482180f2039, 0xd7a89603e010007e837019a0b505802b40e004c, 0xd2083fc1e20ec0640318112051, 0x69041fe0e804381c00ca049, 0x1a4107f83c41d00e1064021c0c8060, 0x29006502c013c092045, 0x34822a012c078039c1ca07f83e41e20ee070833c18c08603a016009c044, 0x1a4106781a4092047, 0x1a41070033c0d2049, 0x12e88843c010007e83841b00d0067828010e060, 0x34820e506782040d2049]
def ts : List Step := [⟨0x34820ff072033c0d2049,78,0x1100f302060160083010502cc00c000c007501ae043c07b816f025805b00998134013005000aa01450276054c0aa815101240468077014f025c03c000d004d00fc05340a9008c02e2018c06a0142027c0540050015a02b205600980162016401580988160022c03f4034004a00700108047817000f005840af813602ba0570055015e02b603ec0ab0023004e02b004b8057⟩, ⟨0x1a41072033c0d2049,51,0x2e803d8122023e0190088813202e8034403180fd01a801a002500380084023c078013602ba01e009f014202a0028007d8156015805680ac81580260058808b00aa012e015c0590056026205840af815c02c005780ad8170011805c40118027⟩, ⟨0xd20833c0d2049,57,0xe70188042002d811101a801a00258072023e05c80480132019c05b406100c000ee02340b980fe012605d40460171029a05480a800a001f605580980116004602c805500ac004e015804b809801e004d80ae816002bc056c0ad015902b004c40b1007800ae05840af815c⟩, ⟨0xd2083e41c20d9034019c092006,10,0x1e000300ea01c8091811f026c05740af815c⟩, ⟨0x348210007403941b00d4068033c10e049,24,0x9e00e803d8003013605900390165015e04d80ae815a02b205600b1007800ae05840af815c02ec00340468093⟩, ⟨0x348210007403941b00d0067821c092044,22,0x34007b01360128027803d007402bc09b015d02b405640ac016200f0015c0b0815f02b805d80468093⟩, ⟨0x69042000fd07c83c41ca0e1067821c0c0049,47,0x508033814b01cc042c03880f402ae014808500f20278044c053807a00f801ec09b015d02b405640ac016200f0015c06000c200e804800328068000404a40950178008605e4096816102be05700bb808d012600340bb0115⟩, ⟨0x348210007e83e41e20e5070833c10e049,25,0xf101ea05400518113015c055c046017a00d000080218179025204b40b0815f02b804540950177011a024c0068176⟩, ⟨0x1a4108003f81f20e5070833c10e049,59,0x3d805f00c901fe0314061805c00d40538062006501d605280a6014b00d001180248099024000cc03880750004000c021804400dc059401a0052007a014004d005401560154097817b02ee02340950127012604d809c815d02c401e002b8176022a04c805a816102be057000680c1⟩, ⟨0xd2084001fc0f9070833c10e049,46,0x6200d201d20190036011f028a01ec0a7815000d2045008880a4015202a8026804f00d000f401d80c700980010093008f02f804d80ae815e02b605680ac81580262058803c005702ec0454099016102be057000680c1⟩, ⟨0x1a4108003f41c80e106c833c10e049,50,0x6e80fb01be032c05f806400c4032006900c401d201b00670145027c054c0a9014f02a002a00348114022202a8051004d00d000f401d80c700980010093008f026c05740af015b02c401e002b816102be05700bb01150180030800680c1⟩, ⟨0xdb387c039810007e83c41ca0dc06803340e004c,9,0xfb02ac019807c010e013c029c09480ac⟩, ⟨0x1af515007301e20e9072837019a04c,6,0x7d815600cc03e008700fa⟩, ⟨0x34822a011688842000f107603841b80d9067833418808703c8190098049,25,0x72000604780128026010c008c0748156018803ec069006600c404d80ae815f02b804540068142029a033806100c0⟩, ⟨0x348222108003f41e20e106c833c19a08703c81c0098049,32,0x23001d40430047009e00e401d0043030203380a6815202fe050809b015d02c401e002b816102be05700bb0115018003080468093025205f808880ac⟩, ⟨0x1a4108003f41e20e106c833c19a08703c81c0098049,31,0x33007480e7010c03ec067808c02ac04240a18144028203e0094017f013c029c0a8014b030405880b0815f02b8045406000c2025205f808880ac⟩, ⟨0x29006702c0134092006,3,0xe80250002⟩, ⟨0xd2083841b2071034019c092006,11,0x47803a816500a404d80ae807800ae05840af815c⟩, ⟨0x1a4108003f41c20d9067821c0f2049,19,0x60c055018500d00610046809302fc04d80ae815e02b601e002b816102be05700bb000d⟩, ⟨0x36ce22008003f41ca0e106b835419e070,6,0x7c009e022e05400a58115⟩, ⟨0x35ea10007e83c41ca0e106c035c1aa0cf066821c0e004c,16,0x1d002740c000c4021005080c38065024204340b10115022204500560118⟩, ⟨0x348210007e83c41c20d806b833c19a0870380190098049,28,0x10c0530067804f0286051001d0180000605e00390188023004d80ae807800ae045406000c2001a0444056008d011e05840af815c⟩, ⟨0x1a4108003f41e20e106c033c19a0870380190098049,37,0x81029803300a1814100e401740bf8003008601ec01c8053008e01d40c4808f011a04d80ae815a02b20560098816200f0015c0b0815f02b805d808a80c0018400340888114⟩, ⟨0xd2084001fa0f106c034019e0cd04381c00ca049,21,0x7b009e028401d811a0008025009b015d02b405640ac007800ae05d800680a202c405840af815c⟩, ⟨0x69042000fd07883841b00cf066821c0e0049,13,0x184031402340c5813602ba01e002b816102be057008a800d⟩, ⟨0x69041e208703c81c40d0049,24,0x36009000f00c600400234018015700080004022002c015c00f40280135026c057403c005702c2057c0ae000d⟩, ⟨0x29006802c0134092006,3,0xec0250002⟩, ⟨0x1a4108003f41c20d8067821c0e0049,15,0x630055015e02b601a00c7000d02ec01e002b816102be04d80ae815c⟩, ⟨0x69042000fe070833c10e049,16,0xaa0634056818f030c02cc0be815d02c401e002b8176026405840af815c⟩, ⟨0x1a4108083840d0049,11,0x15409280b702ba04c40b1007800ae05840af815c⟩, ⟨0xd2083f81e00e106802180d0049,46,0x5d00d002960170042012000d005dc0b2818e00ea003002900eb0120023404c8033008601040378044006a00f4028008b015602d809b013902ba058c0b0015e02b605880c88132016a01dc03c005702c2057c0ae00f0⟩, ⟨0x25808003f41f20f107403841b00cf0668304144060,13,0x11a020203bc0a8810b0298052c08a00830222045408100eb⟩, ⟨0x1a41026812408e045,4,0x11a003001f8002⟩, ⟨0x34820fe070833c0e2049,40,0x1601d40b28123023e064c034019402ae00cc0968044015c022401a80ad007a0140057813602ba058c0b0015e02b604c40b1013200ee01e002b816102be057007801920320064408a8176⟩, ⟨0x1a4107f038419e0cd024811c08a007,27,0x54802d00a10230046803a8095001600280060194009202880ca816202220450099016102be05700c90190032204540bb0043⟩, ⟨0xd6484001fa0f1070833c0e00660300158092045,12,0x2a2053005080710234010004a808e022a02880b10161⟩, ⟨0x1a4107f03841ae0cf066812408a007,54,0x2c80ed02080400043008802d402980a601520286018803000d401f605580118008011e00740488197023001d804d00b100ee03c005a80ac014406540b10111022804c80c9019003220454021804500940134022019600f0015c0b0815f02b804d80ae8176⟩, ⟨0xd2083f81c20cf066812408a007,40,0x29a054804000a100e404680200095011c00740098007000c004403a8198008a065809b013802ba04c804d00b100ee01e002b80f0016a06480c80191022a05d8051019502c405840af815c⟩, ⟨0x69043e20f406e03541a00cd062027010c04c,14,0x6c00cd00bc037805e014202a4053c0a800f0026205840af815c⟩, ⟨0x69041fc0e10678334092045,44,0x6603f007d8037020e0558059814301f004b40bf809e014e06680328121011e01c80020003031c0664021813602ba058805a807700f0015c07800ac032a044408a013202c2057c0ae01920320064408a8176⟩, ⟨0xd2087c02000fd07883701a00cd04081fc0e004c,23,0x42407e0143006603ec094017f006e055809300b301f004ac09680f90150029c0b1016102be05700560114⟩, ⟨0x1a4111407803ac10007e83841a40cf066831812c08603001600ac020,21,0x33002a02cc00c80eb0028048c03e808601c004600388075026805740b1016102be057008a8111⟩, ⟨0x1500730388178078837019a0c804301fc0f206803281600aa04c,10,0xab00f801f605a4033002e021801cc03a0093⟩, ⟨0x1a4115007803981c40e004001fa0f1070834019a0c804301fc0f206803281800ae04c,20,0x6000c401680e3010001c80cf00eb006600dc09a013a02ba01dc03c016102be05700780111⟩, ⟨0x34820fe070833c19a049,70,0x860066020a03ec01800160030004c071807e025a02c80cf8093011c011c0ce80dc01b2033402f8155027a053405e01490176050809f015102a605480a7815003380124025004f003400e401d819b0228044409a013602ba05800af015b02b405640ac0131026402d403b807800ae05840af815c01e006480c80191022a05d80560195⟩, ⟨0xd2081a009a049,13,0xc011a01100c7004c009404d80ae807800ae05840af815c⟩, ⟨0x34820e1067819c0a0049,48,0xda036c0a301480298052c043808c02ae02b8054015200b4044008f00720238044803a800300e0023c02300470018012004880f002c404540c880b40232068003401a1008600ec024804400f0015c0b0815f02b804d80ae8176⟩, ⟨0x1e107703781b80d806b83541a00cf063031014404e,6,0x3680da028c05200a6014b⟩, ⟨0x1a41070833c0a0049,37,0xeb011403a804381a3023c044003a80720016046c0b7004e0080001004a808e034401240218044007603c009b015d00f0015c0b0815f022a064408c81a000d006840bb015c⟩, ⟨0x1b670f804001fe0f1073834019a070,3,0x3e0052809f⟩, ⟨0x34820e10678194092047,55,0x2c00000750020038400e00b000e401e406c8077010a021805c00c101aa0328036003e009203c009b815d00f0015c05a0119009e0134051011c028e05400a28149029e05340a901a5012802a80af015b00a006900d00191022a01a00d0817602c405840af815c⟩, ⟨0x1a41070833c0ca049,46,0xb001801f601d400980e300cc021c03f811000e400340200004008600e40d3014d028405480a801a5012804d009b015d02c401e002b816102be04540c88119034001a00d0817602b8006802780aa00a006900af015b⟩, ⟨0xf007302000ec07083781b80d006683100c004c,3,0x34c0308086⟩, ⟨0x34821d60e707181fe0ee07303841ba0d20678320142096043015409c020,23,0x49005900e202d002f400c806c01d803ac07200d5026805740b0015e02b604c403c016102be057008a8119⟩, ⟨0x1a410e004001c20d906b828012608603e81540a2049,33,0x51006403ec014801702d000c0017802a006c006400980e301660394091813402ba04c40b1001a009e02a8028015e02b601dc03c005702c2057c0ae00f0⟩, ⟨0x1a410f884001ca0d00570280126088038019c0ae04601c8038010007,25,0x210050027007d80090010007c0ab0005002e0018009003002ba03c005600a202c405840af815c015405780ad800d⟩, ⟨0x1a41070833c092046,73,0xb202ce00ac0d580d602d601b005e8075035402080d480d901720034001811d00e404400d40043007203c009b013a02ba05800ad015902b004c4007007800ae02d0007801a009e025804681120284051c0a80149027e05340a9013d02a601ac0a2814f014c023c0d3816102be064408e00aa00a005780ad804d034804640d00068034205d80ae0115⟩]
def os : List (Nat × Nat) := [(372,0x34820ff072033c0d2049), (373,0x1a41072033c0d2049), (374,0xd20833c0d2049), (375,0xd2083e41c20d9034019c092006), (376,0x348210007403941b00d4068033c10e049), (377,0x348210007403941b00d0067821c092044), (378,0x69042000fd07c83c41ca0e1067821c0c0049), (379,0x348210007e83e41e20e5070833c10e049), (380,0x1a4108003f81f20e5070833c10e049), (381,0xd2084001fc0f9070833c10e049), (382,0x1a4108003f41c80e106c833c10e049), (383,0xdb387c039810007e83c41ca0dc06803340e004c), (384,0x1af515007301e20e9072837019a04c), (385,0x34822a011688842000f107603841b80d9067833418808703c8190098049), (386,0x348222108003f41e20e106c833c19a08703c81c0098049), (387,0x1a4108003f41e20e106c833c19a08703c81c0098049), (388,0x29006702c0134092006), (389,0xd2083841b2071034019c092006), (390,0x1a4108003f41c20d9067821c0f2049), (391,0x36ce22008003f41ca0e106b835419e070), (392,0x35ea10007e83c41ca0e106c035c1aa0cf066821c0e004c), (393,0x348210007e83c41c20d806b833c19a0870380190098049), (394,0x1a4108003f41e20e106c033c19a0870380190098049), (395,0xd2084001fa0f106c034019e0cd04381c00ca049), (396,0x69042000fd07883841b00cf066821c0e0049), (397,0x69041e208703c81c40d0049), (398,0x29006802c0134092006), (399,0x1a4108003f41c20d8067821c0e0049), (400,0x69042000fe070833c10e049), (401,0x1a4108083840d0049), (402,0xd2083f81e00e106802180d0049), (403,0x25808003f41f20f107403841b00cf0668304144060), (404,0x1a41026812408e045), (405,0x34820fe070833c0e2049), (406,0x1a4107f038419e0cd024811c08a007), (407,0xd6484001fa0f1070833c0e00660300158092045), (408,0x1a4107f03841ae0cf066812408a007), (409,0xd2083f81c20cf066812408a007), (410,0x69043e20f406e03541a00cd062027010c04c), (411,0x69041fc0e10678334092045), (412,0xd2087c02000fd07883701a00cd04081fc0e004c), (413,0x1a4111407803ac10007e83841a40cf066831812c08603001600ac020), (414,0x1500730388178078837019a0c804301fc0f206803281600aa04c), (415,0x1a4115007803981c40e004001fa0f1070834019a0c804301fc0f206803281800ae04c), (416,0x34820fe070833c19a049), (417,0xd2081a009a049), (418,0x34820e1067819c0a0049), (419,0x1e107703781b80d806b83541a00cf063031014404e), (420,0x1a41070833c0a0049), (421,0x1b670f804001fe0f1073834019a070), (422,0x34820e10678194092047), (423,0x1a41070833c0ca049), (424,0xf007302000ec07083781b80d006683100c004c), (425,0x34821d60e707181fe0ee07303841ba0d20678320142096043015409c020), (426,0x1a410e004001c20d906b828012608603e81540a2049), (427,0x1a410f884001ca0d00570280126088038019c0ae04601c8038010007), (428,0x1a41070833c092046)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 372 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x531a9754a4a4e526292d488a4150c285d4249ec4f026c92e692448d23c91d48e147022290de7b73349980cae6062eb1734b585a12c6161cad052d28493d09604ad1cb8e4c71a3001508a784901f20d5036411408003f81f80e6070032018409c03f01f00f4068021 else (if page<2 then 0x6b13585ab8d586a9b541a28d08674b3819aaccf66632f593cc5862a314d838c166062fd97e0ba95cf2e5571ab825c02df96fab795bb2dd56a2b4e5a62d0167cb395982ca15f8af857aabc95caae2570ab755a8ad25672b3153ca9c5472a2d50aa8354029f14e8a67 else 0x82ac0fe055015809c019ffaff57fa3fcdfd4fe37e73f1df4afa17ce3e35ef2f687b33d85eb8f567a8bd29e84f40797bcb1e44f14783bc19df4ee97663b19d78e9774639d9cbee52728b911c80e3f71e38b1c56dfc6f3b791b8ada86d2b631b0ad846c1b609ad2d63)) else (if page<4 then 0xa0c50368154069fbcfb27cb3b49d4ce9270337d9b74d8a6bf3509994caa635319988cc125ef2e99694afe56d281938491648923b90fc7ce3d11e38f147823ad1d58e6472638f1928c446122cf1618afc57a2b31588a94506281102871c34616d0ac84942060ff056 else (if page<5 then 0xb97dcaae5171bb78db26d6b683b3e5976c155f7af25786bb55cfae75712b655a6aced666b2d594ac8d63aaff566ab0d57aab955aaac5552a9b53fa9f54f6a7953aa9cd4e2a6f534a9954bea5d52ba7a53929b94cea58d25e92d494a49520a8df43da1d50b685141f else 0xd70eb7f5adacdd616b0356fab3d56ea93541a8dcd4661314389dbe3df0ef817bfbdf5ef6f797bbbdd5edef6b7b4bd5dea6f3578cbc5de2af13787bc35e0eee7772bb85dbeeb3754ba75d2ae8f746ba25d0ae8373c))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6092 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6092 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6092 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6092 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6092 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 36, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 356) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg356 : ∀ k : Fin 2, 6271 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 6334 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (356+k.val)-6271) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 358) : 6271 ≤ seedRef (i) ∧ seedRef (i) < 6334 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6271) := by
  have h := origin4Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6271 ≤ i) (hi : i < 6334) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6271) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6271+(i-6271)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6271) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg358 : ∀ k : Fin 2, 6521 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 6578 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (358+k.val)-6521) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 360) : 6521 ≤ seedRef (i) ∧ seedRef (i) < 6578 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-6521) := by
  have h := origin8Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6521 ≤ i) (hi : i < 6578) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-6521) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6521+(i-6521)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-6521) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg360 : ∀ k : Fin 6, 6770 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 6840 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (360+k.val)-6770) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 366) : 6770 ≤ seedRef (i) ∧ seedRef (i) < 6840 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-6770) := by
  have h := origin12Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6770 ≤ i) (hi : i < 6840) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-6770) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 6770+(i-6770)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-6770) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg366 : ∀ k : Fin 6, 6840 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 6882 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (366+k.val)-6840) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 372) : 6840 ≤ seedRef (i) ∧ seedRef (i) < 6882 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-6840) := by
  have h := origin13Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6840 ≤ i) (hi : i < 6882) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh13) (i-6840) := by
  simpa only [show 6840+(i-6840)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt13 (i-6840) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6882, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs358 : i < 358
  · by_cases hs356 : i < 356
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs360 : i < 360
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs366 : i < 366
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State14]
  by_cases h : i<6882
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6882 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6882) hj
    change Sat f (wantedMask (i-6882))
    rw [q]
    exact outGood f good _ hj
