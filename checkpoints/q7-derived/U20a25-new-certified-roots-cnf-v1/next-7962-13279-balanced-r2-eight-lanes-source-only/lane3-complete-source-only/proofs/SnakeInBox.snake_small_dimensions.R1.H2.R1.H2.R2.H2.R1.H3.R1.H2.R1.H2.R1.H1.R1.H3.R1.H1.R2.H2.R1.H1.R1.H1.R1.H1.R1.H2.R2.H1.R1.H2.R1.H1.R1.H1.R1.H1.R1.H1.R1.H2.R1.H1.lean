import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x21804c016004001a004, 0x28806402a013008a004, 0xe005, 0x4640e406a03401680b00500248048010005, 0xcd1046013005801c0080010005, 0x19a2088027012006102480c0010005, 0x248044012005, 0x47007602000f8074022005, 0x25006701800a4032005, 0xa404a005, 0x69b029012805401a00ce0580248110070005, 0x26812408a005, 0x21c04e017004001e006, 0x102821808c02600b0038010007, 0x248044012007, 0xf804401e007, 0x5c01e007, 0x17807c01e007, 0xf806402e007, 0x1780a404e007, 0x3380a404e007, 0x33812408e007, 0x4400a00200088038018008, 0x88013c09202000f8044018008, 0x4400a00300100044018008, 0x880140082029010004401c008, 0x46007002000c8058028008, 0x4600b00380100064028008, 0x4600b0038010006402c008, 0x4a00700300148098048008, 0x4a00d00380148098048008, 0x94019c08203801800a4048008, 0x4a00ee06701c00a4048008, 0x4a00d003801800a404c008, 0x5200d00580248118088008, 0x5200d0058028012408c008, 0x930148064014009, 0x9302480a4014009, 0x112009, 0xcd1046013009302c012403e00a, 0x34d800b, 0x37adba908e030417a061010007402800c, 0x8e03040b8041018807402800c, 0x26807402200d, 0xb404a00d, 0x11a00d, 0x4780bc03e010007c03400e, 0x8140dc03e01800bc04c00e, 0x27807c02200f, 0x4c00e003101700b0050010, 0xcbb6524120010, 0x65d8120010, 0x2080c4052011, 0x388104062011, 0x1a400540104062011, 0x308144092011, 0x126013, 0x4700b803c0100074034014, 0x4700b80410100074034014, 0x1bd702d80f807803b019008003a014, 0x74032015, 0x15403a015, 0x4a015, 0x4780bc03e010007c034016, 0x6688130018, 0x104072019, 0x308164092019, 0x5e010007903b019c092019, 0x3c81840b2019, 0x132019, 0x1d807c03a01b, 0x2d80ec03e01b, 0x1ec07601b, 0x19a207a03341700a4050024c12201c, 0x668813801c, 0x3e81840ba01d, 0x30810404201f, 0x1ba90a083f8100076037018407c01f, 0x30817c0ae01f, 0x30817c0b601f, 0x3f81840be01f, 0x13e01f, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0xb4052025, 0x66025, 0xea025, 0x14a025, 0x19c08e027, 0x14e027, 0x34800c105880b8058028, 0x69b0150028, 0x2080c405a029, 0x2080c405e029, 0x1a6c02080e8062029, 0x388104062029, 0x104072029, 0x34819c092029, 0x3c81a4092029, 0x3c81a40ce029, 0x152029, 0xd3600e805c02c, 0x2d8070036819009802c, 0x1a6c06082f415c02c, 0x7602d, 0x7602f, 0x15e02f, 0x608104072031, 0x1a6c0388104074031, 0x608204082031, 0x162031, 0x10e839817c0b705702a0126036, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x1bd6d9085e01f80790340160082038, 0x5e010007903a019c0b0038, 0x5e010007903a01a00b0038, 0xd3668fc17403a, 0x10407a03b, 0xbf02000fe07d03b017807c03b, 0x1a4006082c415203b, 0xd2002b815803b, 0x17603b, 0x5f010007d03a01b00b803c, 0x17a03d, 0x494040, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37520fe07e02040c2041, 0x6082f4142041, 0x6082f4162041, 0x6082fc17a041, 0x33813c092047, 0x1bc0ce047, 0x6a68190048, 0x30814409a049, 0x30814409e049, 0x3881840a2049, 0x3c81840b2049, 0x5e010007903b019c0c2049, 0x3881a40ce049, 0x3c81a40ce049, 0x6b1819804c, 0xe703781a00cf065031811c04e, 0xe703b81bc0d0067831811c04e, 0x6b1819c04e, 0x7081840ba051, 0x7081840be051, 0x1ac606702400c2051, 0x1b2204981680ac054, 0x1e40ea055, 0x7081840ba059, 0x1b2059, 0xdeb83a412605a, 0x2f808003e81e80d805c, 0x13309280be05d, 0x1be05f, 0x7083641a2061, 0x7083741a2061, 0x70837c1a2061, 0x7083741b2061, 0x70837c1b2061, 0x70837c1ba061, 0x20503901a80cc064, 0xda76c840cc064, 0x1ca065, 0x3f81c40de067, 0x3f81e40ee067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36f9b4d07803a80e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0x34d806b, 0xdbe6c841e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0x6c88126073, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0xfe04001fa0f4072837015a07c, 0xdeb6ea41f807c, 0xdeb6ea41fc07e, 0x3100a804c0240112086, 0x6520114086, 0x31c0ae04f024011e086, 0x34c0e605702a014e086, 0x38c0e606b032018e086, 0x38c0e606b033818e086, 0x126087, 0x1c80e303a01cc0d80648310126088, 0x6a01d00b805802a4148088, 0x19907903a81b00d0064831814e088, 0x648264122089, 0x6482a4132089, 0x8901d40c105f82dc15808a, 0x43a0ea06082f415c08a, 0x12608b, 0x6701780a004e826812808c, 0x8a41d80bc05802b414808c, 0x4001e20ec07403841820be05e02e0140091, 0x708304142091, 0x19d0cd10384142091, 0x6082c4152091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x136093, 0x10007a02f81780b80580290140093, 0x23107502f415c093, 0x166093, 0x4420e907282f0170093, 0x1fa07e03ec174093, 0x7e83c41d00e50708334182093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x3640093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x708304142099, 0x708364192099, 0x7c83841b2099, 0x49609a, 0x30417a09d, 0xe004001820be05e02e01600a0, 0x13309281b20a1, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x39415a0a5, 0x17a0a5, 0x39418a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x10007c83a01b00bd05c02c01520a6, 0x5b82bc1520a7, 0x2c415e0a7, 0x3bc15e0a7, 0x7b82fc16e0a7, 0x7483941920a9, 0x7c83a41ca0a9, 0x1b4ed9083c41d20a9, 0x68f815c0ac, 0x30417a0ad, 0x7883b41ca0ad, 0x3dc0fe07803bc1cc0ad, 0x6082fc16e0af, 0x7c02000f107603a01a00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x3f41820bd, 0x7f82000ff07d03b81bc0be, 0x4940c0, 0x7c83841b20c9, 0x7c83a41ca0c9, 0xe503681980cb, 0x7f83841be0cf, 0x3ec0fe07c03dc1cc0d6, 0x9984940e0, 0x1ce0e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x3d41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x41210d, 0x40a10f, 0x422111, 0x432111, 0x37ae111, 0x408119, 0x410119, 0x420119, 0x42a119, 0x37ae119, 0x40811d, 0x41211d, 0x37ae11d, 0x40a11f, 0x37ae11f, 0x410129, 0x422129, 0x428129, 0x37ae129, 0x422131, 0x410141, 0x420141, 0x428141, 0x432141, 0x37ae141, 0x412145, 0x422149, 0x42a149, 0x430149, 0x41216d, 0x408179, 0x410179, 0x420179, 0x428179, 0x41217d, 0x40a17f, 0x462189, 0x43a18f, 0x438199, 0x440199, 0x450199, 0x45a199, 0x43819d, 0x44219d, 0x44819d, 0x45019d, 0x45a19d, 0x46219d, 0x43a1a7, 0x4381a9, 0x4401a9, 0x4521a9, 0x43a1b7, 0x4401b7, 0x4621b7, 0x4381c1, 0x4581c1, 0x4621c1, 0x43a1c7, 0x4521c9, 0x43a1cb, 0x43a1cf, 0x43a1ef, 0x4381f1, 0x4401f1, 0x4521f1, 0x4601f1, 0x43a1f7, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x43a1fb, 0x4601fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x34d9a41, 0x3535a6d, 0x358da9b, 0x3699b21, 0x37adbab, 0xe805f02dc1600a90530290126036, 0x7282dc12603f, 0xce803941700a90500264126091, 0x7e02000f907283841920b8, 0x8741f00e605b8298126036, 0x4420fd07282e0148093, 0x1ba908883f00c204101f00e0060020, 0x36440e50708364132093030812407c03801800a4040007, 0x1a6c088024c0c204901d00c003e011, 0x1baad9104001ca0e105c0264126039, 0x364410007282dc13209303080e806c01f, 0xd9104a01f00e5049819809203801b00b8052005, 0x6f5f644100072836416e099049818409203b01c00d8052020, 0x2000ce04101f00f00700300148090040008, 0x36440f8072837016e09303c819c0c205802480ec070036014807c030005]
def ts : List Step := [⟨0x1bd6d9103941c20b8050024c0f207003401840b004901e00e006202c0128040010004,52,0x23402f0025807e005801a000100920116025801281350270046c09e8126027604e803b005900b0010008680b60102020007580d7002e000001d002a015002c005a016f01c002dc08b80b101c402a401a016802d205a80b6016d01c202fc06600c4⟩, ⟨0x1b2208003941b20b7049818409203801b00a403e018,61,0x30134022c03b8024004a04ec09b0134025604b0095002002fe018401b0017002c05dc000017e0150019004080b0017402d00b7817c014803a804e003a019803800710104022e02a40b8804e016e02c4074010d022601d0035007902f401080b4816a010003ac06b8027005405b00b680e1⟩, ⟨0x11086d82500e907282dc12603801b00a4048008,13,0x7200b6021c01000db0158035006d00800208043407580d7⟩, ⟨0x7e02000f907403941b00b8,2,0x838119⟩, ⟨0xd91088443a1f809404001ca0d805b824c09203801b00b8052005,19,0x80031805b02f605d00c101810016041008680eb01ae0450013802a02d805b4070814f⟩, ⟨0x37af9a211086d81d20e505b824c07603801b00a4040008,16,0x7a013002b804001d8060406d809d020804340b88079010003ac06b812d⟩, ⟨0x6f5f64422110e87e0380100072836016e0a0049812407603801b00a404001f,51,0x48020803001400120086004c01b803b0085811201da01cc07c80f8020403040ba0182030800000c1812d0252031006f003a0198035006d0104021a03ac06b811402e205a40b5006b00fa0198013802a02d805b4070814f029605780b28167⟩, ⟨0xdeb6ea76f81f808003e41ca0d805b824c0ce06101e00e005201f,21,0x4f00a802a80308083016402f408a810601720608084011901c404100868171009c020007580d7⟩, ⟨0xd9104001ca0b7049818409203801b00a403e018,71,0x100010003b02560498024004d027604e802600bc011e03b008580b901da01cc07c01020102030402d80ba02e8061803180a8016002d00b7818502a6058c0a5814f028805080a080d60300009c03300c401a803680700104022e02a408a004e016c02dc07100b1005403a0086811300e801e40bd004202d205a80b6016d01c2020007580d7⟩, ⟨0x1ac608804001f00e506f03701a00c805b82c01520a004e824c12003b01b008003e008,48,0x128025400c802f019c04040828103018001f00768116023003dc061015302b803980ba015902b005540a001490290051c0a280e401d8031006f00d301b4041008680eb01ae0450029816b011403c001a816802d205a80b6016d⟩, ⟨0x37afb22133024c0c203e01d807c03a011,24,0x7e026401d8051013e0140018001100000024024003a01980138015016c02da038403c808001d6035c0938129⟩, ⟨0x930248044014009,5,0x20002001d00cc⟩, ⟨0x37afb2208003941b20c805b82c0152099049818406c01f,30,0x2601880312047c0b8804e010005e80c5003502e403a0082010d02d005a40b5008a005405b00b680e101d4029405200a1022601d007580d7⟩, ⟨0x358c10007c03941bc0dc068032016e0b00548280126090040018407603801b00c003e005,20,0xe062008e813000a805c40270079010003ac06b818a006a05a00b4816a011400a80b6016d⟩, ⟨0xdeb69b043a10007c03c41d00e506e034016e0b0054828012606802c00ec070036010007c022005,32,0x24c002409d004c00ea03900ba814a02b605740818100019601f007b81740198034c0400104021a03ac06b8117022805ac0b4816a01e002e80b780e2⟩, ⟨0x6f5b6f9ac608003e01ca0de06e03401900b705802a414009304801840b003b01c00d803e005,37,0x7c020003dc08180ef02b405300c680fd016400dc0c60104021a01380b580f0006a05a00b4816a0102020007580d7012202a00580117016205b005480ba02de0388045016d⟩, ⟨0x364410007283641900b705802a413209303080e006c01f,66,0x6e80fd012402c8016804c006e01d400c018800a804f008f0132026c04dc0128017002200000c700910150020405800ba016805bc0c580a101480294075009c0074033007000e2022e02a40b8804e016e02c403c817a010000e40c5003502e403a008980740208043407580d702d005a40b5008a005405b00b680e1⟩, ⟨0x7e02000f907283601700a9,2,0xc100fc⟩, ⟨0x37afb22133073839419c06302f0140093047018409203e01d807c02200c,25,0x930220028805300e301c8025402600190312047c06f80d3009c020008980eb01ae05a40b5018a005405b00b680e1⟩, ⟨0x6c882000e506402dc12606101c00d803e018,85,0x13e00f404e40558076015002380580052017402d005e80bc02de064401780ce0108046005c010501ca03b406000cb00f803dc0ba01900184054c0b18175028c05600ab8155028005100a18142028203580c7803502e403c002e005d030e022806200de0198034c06d00e00100041008b80a9022805c402980b6016e03880b580b102d003a0086811300e803ac06b806a00d605e8021016902d405b00b680e1⟩, ⟨0xd9104001ca0c905b826412606101c00d805201f,67,0x6c0bb00320070026001a80c80050031c04a80c30146044408600dc02160448076807301f203e008100c100cc031006f00d401b4038008b8171009c020005b00b701c405ac0b4016902d405b00b680e100fa05e8074814f029605540af016502ce054c0ba017302c605100a080d501d00410086811300e803ac06b8114⟩, ⟨0x364410007282dc12606101c00d803e018,28,0x18c032407d80f000b801740c9814e028603540c9010402d603a0086811300e803ac06b806a00d605e8021016902d405b00b680e1⟩, ⟨0x3644100072832016e09303080d803e018,46,0x668146005e050800d00d6031400e40c5808a01a60138015006d00b801a80b5806b023e03b00260189006a05c802e8062010003a00b4016f02f20650089810402f4010803a017102d205a80b6016d01c2043407580d7⟩, ⟨0x1b22080039416e09303080d803e018,30,0xa700c60286032407d80d5032a03c002e005d00c40650035806a02f403a0021008002080434089807401d6035c0b5816902d405b00b680e1⟩, ⟨0x12804981a00ce0300148064014008,10,0x160014008c01d00cc0086020007580d7⟩, ⟨0x6f5b64417c0b6052025011e08703a01ca0e104982000e0067030816009203e01d80e005c02c014807c020005,38,0x18004a001c027805e008c012c025c06e802500d0024802d000d004000300058004021a02a4027008001d6035c05b0066004e00a80b6016d01c2018c05900b402de038005b80e2⟩, ⟨0x1b2207c83941c20b8050024c0c204901f00a403e019,65,0x4b00900248020808b012e01640128020002e005800a00000330045408c803a009c010c094011c027a04e0090813500c001bc086805e00be00d001b0168017e033006200b200c2065c0318027025604880538120015202c404000eb01ae02d00b7812400520110023816902d400a80b6016d01c2038005b80e2⟩, ⟨0x5e025008003c819c0b004901c00a4032008,4,0xb0008803b0045⟩, ⟨0x6c881ca0e105c024c0c204901f00a403e019,40,0x33202e8068819a006801bc01b019700c6009c07100bf0198031008681680086020007580d702de04900538120015202c405b812b024404f009180290088011c0b4816a005405b00b680e1⟩, ⟨0x37adb220a004402000f4072837016e0a9050024c0c204901d00e006001f,35,0x2ec0b300ca01cc039c06c010b01a402f001a005502f0034c06d00bf01980310082010d022e05c4027008001d6035c05b00b701c405a00b4816a02d805b407080f0⟩, ⟨0x8003d01e20e807283401780b70580290140093,15,0x40008180ca02b6039806c00e50198034c06d0104021a03ac06b8117⟩, ⟨0x1b2208003e41ca0d905b828012606102480e806c01f,48,0x1ee03f80b80078010e042807f819d016401b8038019c014202900710043010004740910131024602d00b7812400520110023816902d400a807000b701e0046407e005d03360658089807402e2041008680eb01ae05b00b680e1⟩, ⟨0x4001f20e506c02dc152093,18,0x7b80f6010c036407381640320034c06d00800208043407580d7022e03c008c80fc⟩, ⟨0x3644119049819c0c205802480f8076031014007c020008,31,0xc00248051000a00380008088002e0094048008d006600e8027008001d6035c05b80b1005405b00b680e1025004700900135025c0488035006b⟩, ⟨0x34d80e805e82dc1600a9052024c06c02c,8,0x1ee05c003480870100043407580d7⟩, ⟨0x6c882000f907282dc140093030812406c01f,31,0x3e808480ef02c0053406c00e5034201ec035019e033e03f008c80d301b405ac078005d03360658089807402e2041008680eb01ae05b00b680e1⟩, ⟨0x1bd6dd485e01ca0b7052024c0f2067030812406c019,21,0x73020a054005e8175015602e403a8091008a020406a00da01c404100868043010003ac06b8044⟩, ⟨0x1b22080039416e093030812406c01f,36,0x1dc06880cf80ba034603c002e819b0278029c0b78123024004900148044020804340548171022601d007580d7016c02dc07100b1005405a40b5016c02da03840238196⟩, ⟨0xfc84001ca0b70580294140093,13,0xca01da03c407900cc0208043407580d7022e05840aa0164⟩, ⟨0x375223111085001f20e505b829012606101c00d8060020,19,0x418042007300a8021c03f817501ce034c06a00da0100041008680eb01ae05c408c8151⟩, ⟨0xdebeea446222411083e41ca0b7049818407003601800a4040008,18,0x39005b0194007c0788059034c04cc09680cc01a80368082010d01d6035c08b8151⟩, ⟨0x1f9080039416e0a80528280126036,19,0x3e003900710194069407880cc01a80368082010d01d6035c08b811402be05840a88164⟩, ⟨0x1b2211888904420f907282dc14809303080e80700360148080028008,43,0xb80be806700560498041012f0178069805400b0016805bc0d3806001c002000548171016c02dc07100b102ea01fc02600ec02d205a80b6016d01c201b006c80e701a6036808c8104021a03ac06b8117⟩, ⟨0x1bd7070818408202000e8068032008,7,0x26c01e001d024e0490021803e⟩, ⟨0x364410007c839416e0a0049818406c01f,58,0x9f012500f400ec029004d017a02f00d50084009006a408300b9007c01cc026008701d801fc0ba80e7035000980a8805d02c205800b2019f02e6043808c80d301a80368082010d02e201380898074016c02dc071002a02d205a80b60043032c020007580d7011406900b680e1⟩, ⟨0x1b2208003e41ca0b7049818406c01f,36,0x18a03cc05f00e502ac055409f80d0010a05880b0015f02c8067c0d58173021e043808c80c401a603680400104021a0450089807401d6035c0238196011406900b680e1⟩, ⟨0xd360460126058010007c032008,14,0xa0000003c001801d00cc005405a40b500470086020007580d7⟩, ⟨0x232072035019008203801800a4048008,5,0x210256029c0910120⟩, ⟨0x36440f8072824c0c2030014809003e019,26,0x1080a8025a02c00b780b3017401180d681ae01c0038808b80a9009c02dc0588043010003ac06b8026005405b00b680e1⟩, ⟨0x6c882000e505b829414009303080d805201f,58,0x96802002de016c03280b4015005d005680ae015e054806780ed020401f001a006100c000d803801af01e203d407a005901e402fc06600c402dc0388082010d022e02a408a011300e802d405b80e002d602c40b4016902d4010c04000eb01ae06b0013002a02d805b40708196⟩, ⟨0x36440f8072824c0c203e01d00a403e019,32,0x112003c01880a70240007000980150028019c0000056001601000d78060018800e806600a9009c02dc0588043010003ac06b8026005405b00b680e1⟩]
def os : List (Nat × Nat) := [(383,0x1bd6d9103941c20b8050024c0f207003401840b004901e00e006202c0128040010004), (384,0x1b2208003941b20b7049818409203801b00a403e018), (385,0x11086d82500e907282dc12603801b00a4048008), (386,0x7e02000f907403941b00b8), (387,0xd91088443a1f809404001ca0d805b824c09203801b00b8052005), (388,0x37af9a211086d81d20e505b824c07603801b00a4040008), (389,0x6f5f64422110e87e0380100072836016e0a0049812407603801b00a404001f), (390,0xdeb6ea76f81f808003e41ca0d805b824c0ce06101e00e005201f), (391,0xd9104001ca0b7049818409203801b00a403e018), (392,0x1ac608804001f00e506f03701a00c805b82c01520a004e824c12003b01b008003e008), (393,0x37afb22133024c0c203e01d807c03a011), (394,0x930248044014009), (395,0x37afb2208003941b20c805b82c0152099049818406c01f), (396,0x358c10007c03941bc0dc068032016e0b00548280126090040018407603801b00c003e005), (397,0xdeb69b043a10007c03c41d00e506e034016e0b0054828012606802c00ec070036010007c022005), (398,0x6f5b6f9ac608003e01ca0de06e03401900b705802a414009304801840b003b01c00d803e005), (399,0x364410007283641900b705802a413209303080e006c01f), (400,0x7e02000f907283601700a9), (401,0x37afb22133073839419c06302f0140093047018409203e01d807c02200c), (402,0x6c882000e506402dc12606101c00d803e018), (403,0xd9104001ca0c905b826412606101c00d805201f), (404,0x364410007282dc12606101c00d803e018), (405,0x3644100072832016e09303080d803e018), (406,0x1b22080039416e09303080d803e018), (407,0x12804981a00ce0300148064014008), (408,0x6f5b64417c0b6052025011e08703a01ca0e104982000e0067030816009203e01d80e005c02c014807c020005), (409,0x1b2207c83941c20b8050024c0c204901f00a403e019), (410,0x5e025008003c819c0b004901c00a4032008), (411,0x6c881ca0e105c024c0c204901f00a403e019), (412,0x37adb220a004402000f4072837016e0a9050024c0c204901d00e006001f), (413,0x8003d01e20e807283401780b70580290140093), (414,0x1b2208003e41ca0d905b828012606102480e806c01f), (415,0x4001f20e506c02dc152093), (416,0x3644119049819c0c205802480f8076031014007c020008), (417,0x34d80e805e82dc1600a9052024c06c02c), (418,0x6c882000f907282dc140093030812406c01f), (419,0x1bd6dd485e01ca0b7052024c0f2067030812406c019), (420,0x1b22080039416e093030812406c01f), (421,0xfc84001ca0b70580294140093), (422,0x375223111085001f20e505b829012606101c00d8060020), (423,0xdebeea446222411083e41ca0b7049818407003601800a4040008), (424,0x1f9080039416e0a80528280126036), (425,0x1b2211888904420f907282dc14809303080e80700360148080028008), (426,0x1bd7070818408202000e8068032008), (427,0x364410007c839416e0a0049818406c01f), (428,0x1b2208003e41ca0b7049818406c01f), (429,0xd360460126058010007c032008), (430,0x232072035019008203801800a4048008), (431,0x36440f8072824c0c2030014809003e019), (432,0x6c882000e505b829414009303080d805201f), (433,0x36440f8072824c0c203e01d00a403e019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 383 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1b10d7067433819b8cb86143031810bc85a42d115e0a1c4ec274136097c4a023011788783fc1fa0e7072c3901c40dc86dc35e1ae0d6069833018f0c205f42f41780b885a02cc15b0a6853029214009b04742080fd0748358118058028813407e023010004c00a003 else (if page<2 then 0x3a49cf0e667313981c88e4271e37e1be0dda6b33531a88d3666d330995cca863c3181810bee5ef2f09770bae5cf2e69728b845c02da96ccb6457b2b915aca8c54529f14e09bc4da265932498e4c525e92c891e475238110486e42b20690147f03f41f48f2c6e4364 else 0x5582a99542a9d54ca9e94eaa7252da9554a4a5152628fd45ea1b5092845418a094fc27cd3b89c24d9a6b13549a94d3a69934a96a4aba545278932492a3e91a68c7461a301132894448a19506c835418a0b103c81a40c20550027ef3e31f04f7a7ad3d61eacf5479a)) else (if page<4 then 0x72eb935c8ee3e7193835c14e0770037d5be4df16f7b7b5bd0de46e83731b6cd876af3539a8ed3d673338d9c4ce066fb3719b2cd766ab3519a2cd0666b32d994cc165bb2c5960cae6563219904c7f63e2ff97e6be35eeaf71768ba95c7ae216f0b29564ab21588ab1 else (if page<5 then 0x89f44b224d11c88dc46623110086343161890b785ac2d21670b2858427e13709984c425a111082840c1f20f707483941c60df06e833c19a0c905b82bc04a02300f806c0320170097fb3f0df30f6e7b2bd85e18ef87773b69da0ecf7663b19d7ceb7748b9e5cd2e67 else 0x49e64ef27693949c24df26e93449924c726092fc96a4af24f92248e2459228913488643721990548263fd1fd8fe47ee3f51f98fc47ca3e31ef8f6c7b23cd1b68d5469e33d1978cb464a3171878c345f62f717a8ba459e2cd1658b2458e2c515a8acc55e2ad145))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4677 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4677 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4677 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4677 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4677 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 48, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4677 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 368) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg368 : ∀ k : Fin 15, 4677 ≤ seedRef (368+k.val) ∧ seedRef (368+k.val) < 4730 ∧ seedMask (368+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (368+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 368 ≤ i) (hi : i < 383) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg368 ⟨i-368,by omega⟩
  rw [show 368+(i-368)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4730, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs368 : i < 368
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
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2]
  by_cases h : i<4730
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4730 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4730) hj
    change Sat f (wantedMask (i-4730))
    rw [q]
    exact outGood f good _ hj
