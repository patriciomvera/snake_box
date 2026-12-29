import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xa4012005, 0x4a00d003801800a4046008, 0x9401a00700300148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x33760a803400e004c008, 0x9402a00f206801a80b4052008, 0xa4032009, 0x4c8164032009, 0x42009, 0xa2009, 0xdeb82a40c2009, 0x112009, 0x97025806c01e00b404800c, 0xa603300d805c028013408800c, 0x4200d, 0x11a00d, 0x33d198e04c0218030012, 0xcc68278138013, 0x1b00b805a82b414609d04c8220068018, 0xcc03601700a004c8250110018, 0xcc03541920b805a8280132018, 0x492018, 0x1a9c06000e8042019, 0x4c8164042019, 0x12805401a0046019, 0x4a015006801a80b4052019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x35e9ac706b03500b2019, 0x13c09c049022803c01c, 0x4601c, 0x663c13801c, 0x3e01d, 0x10404201d, 0x2080f406a01d, 0x50014209f040010407001d, 0x3e810407a01d, 0x663c13c01e, 0x50018008002080dc05201f, 0xa0030010004101a80b4052020, 0xa0030010007d02080d4052020, 0x97428008002080d4052020, 0x68fc4900c005182000f2068030010406a020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0xb0038010006102e01600a0020, 0x1cc0e40700300074021, 0x34260d006002e016e0a30400180082021, 0x184082021, 0x4c0218082021, 0x26412e0300082021, 0x663c082021, 0x4c02180c2021, 0x36ce0f003f81b00d0021, 0x142021, 0x68ff3760f807901e0074022, 0xcf466ec144022, 0x4a023, 0x4e023, 0xca023, 0xce023, 0x13c023, 0x146023, 0x43a023, 0x442023, 0x331c023, 0x4a015003801800a404c024, 0x9a02d00e803c01c00d4064024, 0x1a80b4052025, 0x5680f405a025, 0x3a80f406a025, 0x19408a025, 0x3380dc052027, 0x1f80dc066027, 0x3b80fc06e027, 0x1bc0ce027, 0x6a01d00b80548290110028, 0x33761a807402e0146028, 0x66ec150028, 0x4b2028, 0xc405a029, 0xd0986d01780b805181b00d006502a811005a029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0xbc02000f206802c015406a029, 0xbc02000f207603a01a006a029, 0x2080e406e029, 0x3c80e406e029, 0x25c0bc02000f207603a01a00c0029, 0xd858a802e00a303881b00c2029, 0x347e0f005181b00c2029, 0x960152029, 0xd8586a414604101f80f406e02c, 0x358fa1306002dc14608003c018008202c, 0x358fa130d4830016e0a3040018408202c, 0x6b01780ad055029011802c, 0xfd07c83c41b00ad054828c13202c, 0x12c06b01fa0bc05802b414602c, 0x6b01e20cd05e02b414802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x2080f406a02d, 0x3e80f406a02d, 0xdeb82000fa074030813406a02d, 0x3e810407a02d, 0x36819409a02d, 0x5c010007103701a009a02d, 0xdb385c01e008003e81a00c202d, 0x3e81b40ca02d, 0x3e81c40da02d, 0x7682f415a02d, 0x97015a02d, 0x35c0be057828c13e02e, 0xd0a679c15c02e, 0x2080fc06e02f, 0x3f810407e02f, 0xb802000e206e03601a00a0030, 0x82031, 0x36819405e02e016a0b20520270130034, 0x1f40da06b03280f806a02e016a0b0056828c130034, 0x11083f81f20b805a82b4146034, 0xd0986d01fa0f905e02e0146034, 0xda03d01780b805a82c8148034, 0x1a40d0986d01aa0bc05c02c8148034, 0xd20684c168034, 0x4ca034, 0x12e0104072035, 0x3e810407a035, 0x3e81d40aa035, 0x3e81d40ca035, 0x6c2c1fe0f807303900ea035, 0x99016a035, 0xd20684c16c036, 0x50018007f0308104070037, 0x12e0104072037, 0x3f810407e037, 0x3f81e40ee037, 0x50018008002080f8078038, 0x970492140040010407c038, 0xd6389703520c005c02dc14608003c8180082038, 0x5e010007903b01d00d0038, 0x19bb12e02a0082039, 0x9240b2039, 0x172039, 0x36179bb04301f80f803a, 0xd4e66ec11603a, 0x6a6b37603a, 0x6a7348203a, 0x3b, 0x6f5c10007d03a01b00b803c, 0x1f40ba03d, 0x1f40da03d, 0x9740da03d, 0x1f40ea03d, 0x9940ea03d, 0x17a03d, 0xa844b8140040016408203e, 0x34819e705b02b808203f, 0x1fc0ee03f, 0x17e03f, 0x2000e106e03601a00c105e02e00c0040, 0x10007603041780b8056828c118040, 0x1b67d4e0284132040, 0x1b670e004001e40c105c02b413e040, 0x10007e83341820b8056828c140040, 0x36ce0f907903a01b00c105b82d4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x1b6711087002000c105c02b4146040, 0xdb387c42000c105c02b4146040, 0x1fe0f906082dc146040, 0x7002000c105f02f0170040, 0x66ec180040, 0x960182041, 0x974182041, 0x35e9a9b06a03300ca045, 0xcdd83c819804c, 0x1840a204d, 0x1c40a204d, 0x3081740aa04d, 0x4c825812405c01e00cc04001fc0e204d, 0x5c01e008003881b00d0050, 0x1c40c2051, 0xd7a6b1c1a8054, 0x3e81840ba055, 0xd7a6b1c1ac056, 0x600218100058, 0x1b2059, 0x1ba05d, 0x1b0b07001980c8060, 0xf004001c20de06a8340140060, 0xf004001c20de06e0340140060, 0x1b6711684001c20d806a8340146060, 0xd1f8380146060, 0xd858380146060, 0x26412e0920180060, 0x1b0b08083e41e2060, 0x9601c2061, 0xd85828c0cc064, 0xe6065, 0x1b0b12e028c0f2069, 0x1da06d, 0x1de06f, 0x6d9c4c825812407c02000f2074034015a070, 0x6d9c1e0070, 0x542070, 0xa801e2071, 0x1b6707e03c80f8072, 0xfe073, 0x1ea075, 0x6d9c1f0078, 0x1fa07d, 0xd8583f414607e, 0x1fe07f, 0x6082e0152086, 0x1ac7cdd8344192086, 0xcf466ec1e6086, 0x1b66d85e7a3376086, 0x8b41a00b00500238118088, 0xcc03601700a004c8258128088, 0x6a01d00b805802a4146088, 0x324132089, 0x970192089, 0x221070833416a0ad04f026412408a, 0x21d04f027012408a, 0x4b010007603041700b5056828c14008c, 0x14208d, 0x3901c407403901b00d4068032415a08d, 0x33415a08d, 0x97417a08d, 0x8801bc0be050027c12c08e, 0x2bc13e08f, 0x146093, 0x5a8274132095, 0x6a82d4132095, 0x5b827c132097, 0x492098, 0x36c0c105b828c13e099, 0x304142099, 0x1f60db03f81f00be05c02dc146099, 0x36c0f906b82dc146099, 0xfd07c8364146099, 0x5c82d4152099, 0x5c82dc152099, 0x5c82dc16a099, 0x7c82e416a099, 0x7c82e416e099, 0x7201f20e80680324188099, 0x110828c13c09c, 0x30414209d, 0x6b01fa0ec05802b414609d, 0x6082f415a09d, 0x30414209f, 0x70837c1ae09f, 0x7f83841be09f, 0x11083041460a1, 0x3841820a1, 0x14a0a3, 0x7e83e41c20c905a82c01520a3, 0x15004001e20ec06482e01520a3, 0x1560a3, 0x1660a3, 0x36c0ff07c830416e0a3, 0x6d9f617a3f12c04041820a3, 0x1ca0a3, 0x1ce0a3, 0x33180a3, 0x13206d01e80bc05c02d41640a4, 0x5a82b41520a5, 0x5b82bc1520a7, 0x4b20a8, 0x7201d00d806803241880a9, 0x4ba0ac, 0x6082f416a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x1620af, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x4ca0b4, 0x7f830417e0b7, 0xfc04001fe0f907403601ae0b8, 0x7e01fe0f907a03a01b00b8, 0x3fc1be0bf, 0x1c407203501980c5, 0x7083641aa0c9, 0x7c83641aa0c9, 0x7c83841b20c9, 0xa844901f008003b81d00cd, 0x3e80fc07c03d41c80d4, 0x1b6708083c81e20e1, 0x46010107c83c81e20ea, 0x36ce0eb, 0x5420f0, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae129, 0x37ae12d, 0x37ae135, 0x37ae141, 0x37ae14d, 0x37ae161, 0x37ae171, 0x37ae179, 0x438195, 0x442195, 0x438199, 0x45a199, 0x4381a9, 0x4401a9, 0x4581a9, 0x4621a9, 0x4381ad, 0x4421ad, 0x4521ad, 0x4621ad, 0x43a1af, 0x4401af, 0x4581af, 0x4381b5, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4521c9, 0x45a1c9, 0x4401e1, 0x45a1e1, 0x4421f5, 0x4601f5, 0x43a1f7, 0x4601f9, 0x9704b0248, 0x9944b8258, 0xa804b8258, 0x9944ba259, 0x542259, 0x33cd9bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x10007f83e41d00d805f02e016e0a3, 0x5c028c0d2029, 0x28c0d2029, 0x9401a007003501680a404c008, 0x25c0d403a01700b505682a414c088, 0x35eb9bb, 0xcdd89241500a20430200060029, 0x3376087, 0x3376249074032410002d, 0xcdd82a014609801c00d405a029, 0xcdd89904b02480d603f41da0b5058028c100071, 0x33760a304c00a4012004, 0x33760e806482e410002d, 0xcdd83601920b80510104072029, 0x33760e8064828810002d, 0x66ec18008001c00dc05a020, 0x19bb06002e016e0a304000e006a02d, 0x33760e8064820005a028, 0x1a1306803001700b70518200082021, 0x19bb07403241800b7040010406802d]
def ts : List Step := [⟨0xcdd89741920c005c028c10007f02080dc05a029,37,0x10802b4049c08c005f0070001004e8048011c04ac04600da025a04c00ae00dd01bc05b00b18161012e05780b0009802c405900b50166001200c40ba005a021c043408a8099⟩, ⟨0xcdd83a01920c0040010406802d,59,0x20007500e8029e05340a280df02860508076011900ea01dc05100a4011c01b404a8179003e004c08a80e2006a00d000b8023007205d0014005a011205e006000bf026005700b1809601b805b00b0809702e204340768106021405cc0bb0082010202600b1016402d405740ad8099⟩, ⟨0x66ec1d00c9040010406802d,6,0x8980b201b605e80b60171⟩, ⟨0x1b0b08003e41a00c906082f01700a303e81740aa040,5,0x124014a031c05e80c1⟩, ⟨0x19bb0e083a019208003e80dc06802d,68,0x24a048406780d301f801e405d0170000000280018048013405f009300d6017801fc040014e02a405340a2814a029204b4099815c021a0418085005302cc05d808b008101b001c806800dc015c04300af815d02b605cc08a81560226036c058817b02e203740b6808201bc05b00b18161012e05780b0009802c405900b50099⟩, ⟨0x33761c008002e01640ad0520248080034,27,0x1ec0a2013501ca03cc07f00ab0150025806e80de02d8058c0b0809702bc058008b00b1010202600b1016402d405740ad8099⟩, ⟨0x66ec1d00c904000dc06802d,47,0x234048805b01ae01f406d009502fa04d00ae016602ec035803f8145029205f8086015f01bc058c0b0809702bc05800768116022a055808980db02d805b4058817b010202600b1016402d405740ad810602e204280b98099⟩, ⟨0xcdd89204421b607f03041700b705182000e2034,37,0xfd01e403fc03e016f00fa04ac06e80de02c6058404b815e02c0020808d8136027c054804001450214041808b011502ac044c06d816c010202600b1016402d405740ad8099⟩, ⟨0x33760e8064820006802d,50,0x9300af02580600044817f00fe02000a38152028a05200a4817e022c034005701150218055808980db016205ec040808202be05740ad80dd01bc058c0af0160013005880b2016a01b805b00b0809702da05c408680ed020c04280b98099⟩, ⟨0x19bb0e083241700b705a82a014608003c80d405a029,28,0x180005002c00ee017803f400a80f2020800300b70175000c015c09a0161012e05a800d012d02b805980a48147029004e00a58099⟩, ⟨0x33761c107403241820b705a82b410002d,50,0x1800b8016c00dc05a80c6017802a4092012301ec030009580aa0216041008600b20264057006f016302c2025c0a48147029000e80c1005f02b2022003a018102ec05c40af815d02b603740b6015e02c002600b1016402d401040b98099⟩, ⟨0x19bb06002e016e0a304000d405a029,3,0x1580ba80b1⟩, ⟨0xcdd83a01920b705a82b410002d,39,0x17808c00ce018c0298095810501ce047405580b00306043008b00b20308057c0ae815b01ba03780b6016302c2025c0af0160013005880b2016a02e205cc0bb01590110060403a0099⟩, ⟨0x33761b406a03301780b8051819405a029,19,0x15003700b4016a05740ad80dd02d805780b0009802c405900b300bc02c2025c0b50099⟩, ⟨0x66ec1d00c905a82b410002d,63,0x2e8068811700e2039806a00e90152061800a8138028a052c0a480ab0198043008b00a7019605d0015804b001200280b700450006015404481850034017c0ac8088025a04c0099815c02be05740ad80dd01bc05b00b18161012e05780b0009802c405900b5005302cc05c40b98047030205d803a0099⟩, ⟨0x33760c906082f01700a304001f40d805502000f006a029,32,0xb0030006b80a5018e05f005e80c10134021409a015c01b80598086011301b6057c0ae815b01bc05b00b18161012e05780b0009802c405900b50099⟩, ⟨0x1b6712c08b42000e106a83401920a3,3,0x31409100ca⟩, ⟨0xcdd87c01fe0e806483041780a004001c408002d,54,0x91811f010e035803600b5024a033c03c80bb00ba03180c480bc031005540a6014b015604cc0ae00dd01b805b4086810e00a605980bb010c0226036c0b8815f02ba056c0b980de02bc058004c016202c805a8035818100e4025406d016c02c6058404b8099⟩, ⟨0x33761f008003b01d00d005802000fa071034018406002d,20,0x19e01e408d00bb00e004cc0ae00de02d8058c0b0809702bc058004c016202c805a80390099⟩, ⟨0x6d9c4b010007f83841aa0d006483041700ad05182800c0040,7,0x30c0900150015802b40a58189⟩, ⟨0x36ce1c008003fc1c20dc06803041700ad05182800c0040,5,0xc40240054005600ad⟩, ⟨0x19bb07f83a01920c1056828010002d,56,0x188040c0a880fd029605240c680c10134021405e018c018e062c0800073031401c8035809501b40570029816602ec060408d80d001b802b8086015f02ba056c0b980b300e8044c06d817101ba05b408e018701bc05b00b18161012e05780b0009802c405900b50099⟩, ⟨0xcdd83a01920c1056828010002d,44,0x19e046808c006f017202d405480d902560638099815c02cc05d808d80d001b802b8086015f02ba056c0b980b300e8044c06d817101ba05b408e018701bc05b00b18161012e05780b0009802c405900b50099⟩, ⟨0x66ec1d00c906082b410002d,27,0x8801380210022004807980fe0202063c00d00db025a05700af0160013005880b2016a02d8043c0b3017602e205cc0c08099⟩, ⟨0x33760e806482b410002d,40,0x10c0118065804c009602540b4017900120238044802900d401580c200b10320061c03a015d02b604b4097813002b8058c0b08097013005880b2016a02d805980b88173008e06040bb0099⟩, ⟨0x19bb074032410002d,43,0x32c0258071012a05a0006808c0012003c0470089005201a802b01840162036c0898156022a0644023818102cc05d80b9817102da05740ad812d025c04c00ae016302c2025c04c016202c805a80b60099⟩, ⟨0x33760e806483001700a304001f406a029,57,0x12101c8005408a00750270053c0a0814d027604e409d00e1022601dc05100a402ae0470044808e006200d401a00320066005c01c808400540574098015c012c03700b0809700d0019c0ad8160013005880b2016a01c6030005f816c010602c40348192021a03b40870099⟩, ⟨0x19bb06803001700a304001fc078038,16,0x11200c8019808c005a02380ae815b0260057004c016202c805a80588099⟩, ⟨0xcdd83a01800b805b828c11008003b01a00c003d01a80b0052020,27,0x1c002001600920384016005901200184096813402b8058404b815f02ba01a00b0009802c405900b5015b010602c40348099⟩, ⟨0x33760e806803001700b7051822010007f03400d4058029,47,0x3d405f003a028e007000e813d01e200580328156022603840310195014600bc0bb813002b8057c0ae806800ce056c05f80410256036806f016302c2025c06e816c02bc058004c016202c805a80500194010602c40348099⟩, ⟨0x33760e806483001700a304001a006a029,47,0x23402c80d7020e027c08e011301900560063808f014202280460089032c065009580da012a064c0ae81300268057006e80de02c6057806e0161012e01a00b0009802c405900b5015b01c602fc0b60083016201a40c90099⟩, ⟨0x50018008002080e006a023,5,0x2e004800d80100044⟩, ⟨0xcdd83a01920c005c02000d0035,38,0x6a80d4012a019404200a0005c04f801a813a02ae0140029019700760660041813002b8037406f016c02c6058404b815e00d201a0033819202b6058004c016202c805a80588099⟩, ⟨0x1a1312c03f81fa0be05e02e016e0b0056828c06802c,11,0x1f807a014602a8051c09f813d01e201940ab0069⟩, ⟨0xcdd83a01800bc05c028c11008003f80e006802c,35,0x240030806201c2044c0cd00890256023006d015d01ba03780b6016302c2025c0af006800ce056c0b0009802c405900b500a4005e04c00ae0035010401a40588099⟩, ⟨0x33761a907403601920bc05c028c06802c,26,0x74008000c6053c0a68145027c04ec09d015d01b805b00b0809700ce056c0b0009802c405900b5010d020c04240850099⟩, ⟨0x33761ac07882f014608003881b00d005c01800b004e025,29,0xcb009c012803c800e016e02d4008006600c604c4099815c02c6058404b80dd02d80578033815b02c002600b1016402d404180848099⟩, ⟨0x33760e806002e01500a304402000d003d01c00d0058029,57,0x11e0192006c00f012601780200088014602aa054c09f8140033a0014002012b0138026c06c8095033604b40ae00dd01bc058c0b0809702bc058003d00b1018002fc0b60082010202600b1016402d405740ad810d020c042805000d202540560003801602ac044c0348099⟩, ⟨0x19bb07403241800b805182000d003d,22,0x49019e01c201400ce00a000d0058004c016202c805a80ad80e300d2064805880c0017e05b00cc8099⟩, ⟨0xcdd83a01920c005c028c100068,31,0x1880708089019002480458093005c067c0ae813002b8058404b806802c002600b1016402d4056c07180bf02d800d4041019900d206480588099⟩, ⟨0xcdd89701920b80510164082039,5,0x5202ac05c804980c0⟩, ⟨0x37ae26412e092018006801c00c004c024,7,0x8005811300a403200ab012d⟩, ⟨0x66ec1d00c906002e0100068,37,0x4f0222000400c800801e200580d101a10272010801e803c00760680040808203320574096815c02bc019c0ad8160013005880b2016a01c601a40c900bf02d801e80588099⟩, ⟨0x66ec4922200cc02f81700b705a828013e08e04401980c8059,17,0xc20204006c00f00bc01de03ac07000f001e200580b18161012e05a80600099⟩, ⟨0x66ec1d00c906002e0144080,51,0x4480b4811302ac06900760076011201e0046009501480098017802e010200d809c8137004a066001000400088010c021003e007e068401d815d026005700b18161012e0578033815b02c002600b1016402d4038c0348192016202fc0b60099⟩, ⟨0x33760e80648300170080,51,0x2240300165025600b80940064014800d4095008f012603c409e015702b0055801d005000a201480668167008206940d1813002b8057c0ae80dd025203780b18161012e057803480670324056c0b0009802c405900b500b1018002fc0b60099⟩, ⟨0xcdd89704920c005c82dc146080,41,0x5c0146012404a8004003a00a80b3808101ae014407c80fb01f005740ad812d026803780b18161012e05780b0009802c405900b5008f001000b800c001601e202fc0b600b10260057004a0099⟩, ⟨0x66ec4b824906002e4146080,42,0x26800500b800740b380d700a203e807b8081013c021004a808c0112069c0ae815b026803780b18161012e05780b0009802c405900b5008f001000b800c001601e202fc0b600b10260057004a0099⟩, ⟨0x337625c1248300172080,23,0x5ac02880f70102066001d81a801e205740ad813002b805780b0009802c405900b5016c00f402c404a0099⟩]
def os : List (Nat × Nat) := [(377,0xcdd89741920c005c028c10007f02080dc05a029), (378,0xcdd83a01920c0040010406802d), (379,0x66ec1d00c9040010406802d), (380,0x1b0b08003e41a00c906082f01700a303e81740aa040), (381,0x19bb0e083a019208003e80dc06802d), (382,0x33761c008002e01640ad0520248080034), (383,0x66ec1d00c904000dc06802d), (384,0xcdd89204421b607f03041700b705182000e2034), (385,0x33760e8064820006802d), (386,0x19bb0e083241700b705a82a014608003c80d405a029), (387,0x33761c107403241820b705a82b410002d), (388,0x19bb06002e016e0a304000d405a029), (389,0xcdd83a01920b705a82b410002d), (390,0x33761b406a03301780b8051819405a029), (391,0x66ec1d00c905a82b410002d), (392,0x33760c906082f01700a304001f40d805502000f006a029), (393,0x1b6712c08b42000e106a83401920a3), (394,0xcdd87c01fe0e806483041780a004001c408002d), (395,0x33761f008003b01d00d005802000fa071034018406002d), (396,0x6d9c4b010007f83841aa0d006483041700ad05182800c0040), (397,0x36ce1c008003fc1c20dc06803041700ad05182800c0040), (398,0x19bb07f83a01920c1056828010002d), (399,0xcdd83a01920c1056828010002d), (400,0x66ec1d00c906082b410002d), (401,0x33760e806482b410002d), (402,0x19bb074032410002d), (403,0x33760e806483001700a304001f406a029), (404,0x19bb06803001700a304001fc078038), (405,0xcdd83a01800b805b828c11008003b01a00c003d01a80b0052020), (406,0x33760e806803001700b7051822010007f03400d4058029), (407,0x33760e806483001700a304001a006a029), (408,0x50018008002080e006a023), (409,0xcdd83a01920c005c02000d0035), (410,0x1a1312c03f81fa0be05e02e016e0b0056828c06802c), (411,0xcdd83a01800bc05c028c11008003f80e006802c), (412,0x33761a907403601920bc05c028c06802c), (413,0x33761ac07882f014608003881b00d005c01800b004e025), (414,0x33760e806002e01500a304402000d003d01c00d0058029), (415,0x19bb07403241800b805182000d003d), (416,0xcdd83a01920c005c028c100068), (417,0xcdd89701920b80510164082039), (418,0x37ae26412e092018006801c00c004c024), (419,0x66ec1d00c906002e0100068), (420,0x66ec4922200cc02f81700b705a828013e08e04401980c8059), (421,0x66ec1d00c906002e0144080), (422,0x33760e80648300170080), (423,0xcdd89704920c005c82dc146080), (424,0x66ec4b824906002e4146080), (425,0x337625c1248300172080)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 377 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x334199ccc266032f9934c6262f3149884c3e61b30c9860c205f02e69724b905be2d39698b445852bc9550aa254c29f94e0a6c52b2919420a044fb27c922490847e23c113888c4251e38c486182ab14909f84dc22410f087042020e10606ec3721b00d7869c346048 else (if page<2 then 0x4cca65931e9804bda4952408fe47ca3c11cc8aa454a25912888e43d21e10cc859429a14908283f41da0d905a829410204d02480a3fb1f34f987c93b69db0ed67673b21d8cec274a39d1ce0e6472938a1ba8dcc6e33669ac4d586a634b9a04ce867233719b4cd866b else 0x6f2b741b8cdba6bab5619a6cbf65e32ed958bc15c7ae3966cb315942c9d64cb2058f2c61616b095812bf15c2acb564ab1956eab655a2acd564ab15582aa1544aa154f2a69528a4251ba8b94369ff4fe27dd3e09e74f227753b29cd4dfa6f136c9b14d7268933c99a)) else (if page<4 then 0x9bdcdda6cb3579a7cd3268f3419a04cf267733a998ccae64f2fd95ecaea51727392d492648d24591e488e41520990347ee39b1c48d944021fd0f5874c2c615b0ab84cc1ca0c705c82d40e206cfe57d13e65ee6f2f7843bb1d50e95744ba21d0ee8573f3859c12dfe else (if page<5 then 0xbd0de7ef3d797bcb5e4ef25786bc15ddeeed76fbaddd0ae216f0b685af2d5f689b3cd9d2cd965eb13d7debab5b4ad8d6c2afb54ba91d466a0b4e4a6a533e9814b7a58d29694347fa30511a8374079fdcfde7ed3f49f94fc27d13e79f1cf8677f3b49d44e9a72937e else 0x1baddd2ee8f745ba0dcaee4f723b87dc16e036ebb71db76d9b689b0fccb650324f86bc3561a70d1865c32618f0c5860c2ee14f0a5851c28612f089839c1c60d3033816befdf7afa17cebe6df32f957c9bdb5ecef637b0bd45e96f497a3))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 37, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 357) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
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
theorem origin3Pg357 : ∀ k : Fin 1, 6379 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6440 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (357+k.val)-6379) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 358) : 6379 ≤ seedRef (i) ∧ seedRef (i) < 6440 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6379) := by
  have h := origin3Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6379 ≤ i) (hi : i < 6440) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6379) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6379+(i-6379)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6379) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg358 : ∀ k : Fin 1, 6440 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 6487 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (358+k.val)-6440) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 359) : 6440 ≤ seedRef (i) ∧ seedRef (i) < 6487 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6440) := by
  have h := origin4Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6440 ≤ i) (hi : i < 6487) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6440) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6440+(i-6440)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6440) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg359 : ∀ k : Fin 1, 6532 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 6588 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (359+k.val)-6532) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 360) : 6532 ≤ seedRef (i) ∧ seedRef (i) < 6588 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6532) := by
  have h := origin6Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6532 ≤ i) (hi : i < 6588) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) (i-6532) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 6532+(i-6532)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt6 (i-6532) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg360 : ∀ k : Fin 1, 6871 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 6934 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (360+k.val)-6871) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 361) : 6871 ≤ seedRef (i) ∧ seedRef (i) < 6934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6871) := by
  have h := origin12Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6871 ≤ i) (hi : i < 6934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) (i-6871) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6871+(i-6871)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt12 (i-6871) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg361 : ∀ k : Fin 5, 6977 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 7031 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (361+k.val)-6977) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 366) : 6977 ≤ seedRef (i) ∧ seedRef (i) < 7031 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-6977) := by
  have h := origin14Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6977 ≤ i) (hi : i < 7031) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh14) (i-6977) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  simpa only [show 6977+(i-6977)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt14 (i-6977) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg366 : ∀ k : Fin 11, 7031 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 7086 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (366+k.val)-7031) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 377) : 7031 ≤ seedRef (i) ∧ seedRef (i) < 7086 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (i)-7031) := by
  have h := origin15Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7031 ≤ i) (hi : i < 7086) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh15) (i-7031) := by
  simpa only [show 7031+(i-7031)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt15 (i-7031) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7086, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs359 : i < 359
  · by_cases hs357 : i < 357
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs358 : i < 358
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs361 : i < 361
    · by_cases hs360 : i < 360
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs366 : i < 366
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State16]
  by_cases h : i<7086
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7086 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7086) hj
    change Sat f (wantedMask (i-7086))
    rw [q]
    exact outGood f good _ hj
