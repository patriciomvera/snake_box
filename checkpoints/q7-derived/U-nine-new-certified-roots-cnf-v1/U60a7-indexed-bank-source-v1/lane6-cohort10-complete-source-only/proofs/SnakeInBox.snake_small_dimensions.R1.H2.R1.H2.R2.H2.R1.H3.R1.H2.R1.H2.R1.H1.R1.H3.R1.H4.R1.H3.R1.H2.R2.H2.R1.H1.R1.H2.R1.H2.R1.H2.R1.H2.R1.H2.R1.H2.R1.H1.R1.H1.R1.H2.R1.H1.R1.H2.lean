import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x28c06602b013808e006, 0x11c04e007, 0x37ae0e004001840b8050018007c018008, 0x37ae26412c09200c204101f807c018008, 0x32009, 0x37af9e805102180c2009, 0x26010c009, 0x6f5c0b803c010007402800c, 0xb403c00d, 0x5681b405a00d, 0x37ae07d03080b403a014, 0x9a02d00e803c01c00d4048014, 0x2c80e4032015, 0x4c8164032015, 0x12a015, 0x16c0a2050821806c018, 0x26010c018, 0xcc036017009904b0250110018, 0x26412e0284132018, 0x384142018, 0x492018, 0x4a015006701a80b4052019, 0x6f5c1f00e8064830014607803800d4052019, 0x2080e4052019, 0x2080e406a019, 0x25c1240380072019, 0x308164092019, 0x3081640ae019, 0x3c81840b2019, 0x21803c01c, 0x17c07e01f, 0xa804001a008203c01c00a4048020, 0x50018008002080f0070020, 0x6c2c1d208603c8104072020, 0x50018008002080f8078020, 0x25c124050018008003e8180082020, 0xb0038010006102f01700a0020, 0x142021, 0x4a00d003801800a404c024, 0x2500a803400e0052024, 0x5681b405a025, 0x1b40ca025, 0x14a025, 0x19e8054028810c028, 0xdb302a010c028, 0xcf302e010c028, 0x6a01d00a90530290110028, 0xd4d02a0146028, 0x4b2028, 0xdeb6c2c2500a803400e005a029, 0x3c8104072029, 0x3500e805c02b01520a30400184080029, 0x7482e4152029, 0xc8056021809002c, 0x6b01d80ad055029011802c, 0xd4d06b01d80b0055029011802c, 0x6b01d80bc056829011802c, 0x6b01d80bc05682a811802c, 0x96014602c, 0xd0a679c15802c, 0x4ba02c, 0x3e81b409a02d, 0xdb385c01e008003e81a00c202d, 0x6b1c2e00fc07c03c81e00e003f01e00c802d, 0x3e81b40ca02d, 0x3e81c40da02d, 0x6b81dc0be057829811c02e, 0x6b81fe0df057829811c02e, 0x97015e02f, 0x82031, 0xd20684c4900e006082f4080034, 0x66304420ec05e02e016a0b0056829010c034, 0xd20684c168034, 0x4ca034, 0xd20684c16c036, 0x2080fc072037, 0xdc983f81f80c00308104078038, 0x4b80e00600164082039, 0x9240b2039, 0x172039, 0x1f40da03d, 0x17e03f, 0xc80600218090040, 0x1a9c0640300090040, 0xcc0600218098040, 0xf806002180f0040, 0x35380fe07e030010c040, 0xdb3030010c040, 0x7002000c105f02f0170040, 0x4b82480700304172040, 0xd4e68fc180040, 0xdeb68fc180040, 0x6a68180040, 0x1bd605c826010c041, 0x36160e906002a410c041, 0x304142041, 0x1f20c905c02a4146041, 0x290068030812408c044, 0x1b40ca045, 0x67817c09e047, 0x3617a3f07482a40f0048, 0x1a9c064028810c048, 0x1b66d4e032010c048, 0xdeb032010c048, 0x6a68190048, 0x1840a2049, 0x3081640ae049, 0x3c81840b2049, 0x14409804301840b2049, 0x14409804301e40b2049, 0xdeb033010c04c, 0x1d80e806c033819a0c9062023011004c, 0x1d80e806e03601aa0cd064823011004c, 0xec07403841aa0cd064823011004c, 0x3981c407603901a00cd065032011804c, 0x11083b01b80d0067033411804c, 0x66028413204c, 0x3591a9b11083b01c80d0065032015a04c, 0xd646a6c19804c, 0x6b1819804c, 0x3e81b40ca04d, 0x3e81c40da04d, 0xe703b81bc0d0067831811c04e, 0x97019e04f, 0xa840da051, 0x358e1f808003fc1f20e806c02e00ac054, 0x3a80f306e0360126054, 0x1aa055, 0xd7a6b1c1ac056, 0x6b241ac056, 0x6c281ac056, 0x1b2059, 0x1f40da05d, 0x1be05f, 0x1b0b07001980c8060, 0x1b0b07203800c8060, 0x1b0b07803800e0060, 0xd20838010c060, 0xdb3038010c060, 0xdeb038010c060, 0x1b0b08083c4182060, 0x1b0b07f03f01c0060, 0x6bd41c0060, 0x708374142061, 0x808384142061, 0x9601c2061, 0x1b66d8581a80cc064, 0x1b0b07801c00cc064, 0x1b0b07c03900f0064, 0x6bd41c8064, 0xd9c6c2c1c8064, 0x1b40d2065, 0x3e81c40da065, 0x1ca065, 0x1ce067, 0x1d2069, 0xd9c83e00f006a, 0x1b6407503981c806a, 0xdb36ce41d406a, 0xfa06b, 0x1f40ea06d, 0x2040fa06d, 0x1da06d, 0x3781b6507903c00e4070, 0x1f00f007303900f0070, 0xf907903c41d80ea07403401780ad0550290118070, 0xdeb6c2c3e00f906802b4152070, 0x7c02000f10728334152070, 0x1af5d1f83a4152070, 0xf803fc1e20ec0740340160070, 0x1b0b07c83a4192070, 0x3e00f107583a01a0070, 0x7c01e20ee07603a01a0070, 0x7c02000f107603a01a0070, 0x6d9c3e010007603a01a0070, 0x7c02000f107703b01a0070, 0x1b0b07803981c8070, 0xd9cec2c1e0070, 0xdeb6d941e0070, 0x6d9c1e0070, 0x542070, 0xde06d9c1e4072, 0xfa073, 0x3cc10c078, 0xdeb02a4146078, 0xd7a8404182078, 0x1b0b07c03981c8078, 0x1bd607c03981c8078, 0x6d9c1f0078, 0xde06e4c1f0078, 0xfe07d, 0x1fa07d, 0x6f5b67207d, 0x6bd41fc07e, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x2210510248114086, 0xdb3e8fc1fc0fc0700288130086, 0x110828813a086, 0x10e828813e086, 0x6798144086, 0x6a68144086, 0x6082e0152086, 0x6a681ca086, 0x3e41e6086, 0x3724086, 0x7201ce0d80680324188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7201d00e506c0334192088, 0x7201d00e706c033c192088, 0x142089, 0x15608b, 0x14208d, 0x14208f, 0x12a093, 0x12e093, 0x1a6093, 0x7501e80d806a8348188094, 0x3a80f306c035419a094, 0xeb07481ec0f206f035c18c096, 0x7583a40ff073835c19e096, 0x6b82dc132097, 0x28413e097, 0x8c41c00c00508278138098, 0x492098, 0x304142099, 0x384142099, 0x6634142099, 0x6a68142099, 0x6bd4142099, 0x25c1240380172099, 0x663413c09c, 0x3780fc06002f416809c, 0x3b80fc070037419809c, 0x2f414209d, 0x30414209d, 0x37c14209f, 0x11083041460a1, 0x1620a1, 0x26412e030417a0a1, 0x3841820a1, 0x66341820a1, 0x6a681820a1, 0x1a20a1, 0x66341c20a1, 0x67981c20a1, 0x6a681c20a1, 0x3f81f80f207503981c80a2, 0x4420f207503981c80a2, 0x22107f83981c80a2, 0x14a0a3, 0x14e0a3, 0x1bd607c03001500a3, 0x2e01520a3, 0x1560a3, 0x7e03c41c20a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1b0b08083e41e20a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x6d9b6160a3, 0xff07c83541920b505802a414c0a4, 0x8841e80ec07403941880a4, 0x5e82d415a0a5, 0x7282d415a0a5, 0x7382bc1520a7, 0x4b20a8, 0x11083b01d00e506a833416a0a9, 0x25c07c83801720a9, 0x7c83a41720a9, 0x3900f906a83341920a9, 0x6a815c0ab, 0x1d60ab, 0x4ba0ac, 0x7f830417e0af, 0x7f83bc1ce0af, 0x4ca0b4, 0x7a83941aa0b5, 0x7e02000f907b03a01aa0b8, 0x7e01fe0f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x12e03e41820b9, 0x3fc1de0bf, 0x8002020fe07e03e01c00c0, 0x26412e09201c00c0, 0x6a83341920c5, 0x7283541920c5, 0x6e835419a0c5, 0x72835419a0c5, 0x6b833c1920c7, 0x73833c1920c7, 0x3bc1ce0c7, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x12e03a41ca0c9, 0x7c83c41d20c9, 0x1bd6d8583e41d20c9, 0x72819c0cb, 0x7c83d41ca0d5, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x4041e20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x3d41d20e5, 0x1d60e5, 0x1e60e5, 0x36cdb0b07c83c41d40e9, 0x36cdb0b12e03e41d40e9, 0xd7a83e41e20e9, 0x22107f03f01e40ea, 0x1fe0eb, 0x1b6708083e41e40f1, 0x1fe0f3, 0xdeb6e4c1fc0fc, 0x41a129, 0x37ae129, 0x41a135, 0x418141, 0x428141, 0x37ae141, 0x41a147, 0x41a149, 0x42a161, 0x37ae161, 0x37ae171, 0x438199, 0x440199, 0x4621a9, 0x4421ab, 0x4421ad, 0x43a1af, 0x4421bd, 0x4401c1, 0x4421c5, 0x4381c9, 0x4401c9, 0x45a1c9, 0x4601c9, 0x4421cb, 0x4421cd, 0x43a1cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x4421dd, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4401f9, 0x4501f9, 0x440201, 0x9704b0248, 0xa804b8258, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a3f, 0x3539a41, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3671af5, 0x36cdaf5, 0x3781af5, 0x36c9b0b, 0x6f5b727b39, 0x37adb67, 0x37adbc1, 0xc0054028c080038, 0x3b81cc07e03b01c00cd050827011604c, 0x110828814208603e81b40c202d, 0x1ca0c9050826410c07d03c01b40c202d, 0x508218100058, 0xf8072828410c07d03c01b40c0019, 0x13283201800980430200090029, 0x1c80e006002180c0040, 0xd405082180fa06d, 0xa0030010004101e00a4040019, 0x1ca0e105082180fa06d, 0x1bd70a003941800a104301f40da019, 0x12e89201ca0b7050826410c07d0368180082039, 0x7201ca0cd05082180f206102c8104072018]
def ts : List Step := [⟨0xdeb85001ca0c005082180fa06d,53,0xe0022001c06f001d01000008035006900ca05f40c38154029605f0002818600e8002401e800f022a00f0025804d009e05a40110020008a05ac02d016d02e005c8073001000280614069802500a00210041817e014205bc065816a02d003200808184⟩, ⟨0xd6487e02e00e506c035418208003e81e00c2056,16,0x7800f808e813901360470098012f025c02f005c80c102e802040b900be⟩, ⟨0x2200b803941820a104301f40da061,31,0xfc01e0129025404a0067812200ca05c00c4816302a803d006980be017e020c0c10099026c04040b780cb0308007000d801a02fc028400800e2⟩, ⟨0x4b8248070030410c040,4,0x21c03280b30059⟩, ⟨0xb803941820a104301f40da061,9,0x17c0314040401e018b01c2038802f8184⟩, ⟨0x348012808003fc1e20ec07283801820b805082180e0067,27,0x478057805802be0544023810c0090011800a802b019403d00778168019004040790010007804540c580e101c4017c0b4816b⟩, ⟨0x36cf9e80f804a02000f107603941a00cd04301c0070024,6,0x13802b0136029c0570101⟩, ⟨0x6f5c2800e505082180fa06d,62,0x32806d01a205fc09a012e01b4036406b80c402f605540ae815802b605840af818e009e0634092016900ec05c00b5817201180220043008d01120228047018c0050010401e81150078062c00800e101c4017c07601880292050007a00d3017e0288041817e0142060804c810102e205bc0658184⟩, ⟨0x6f581ca0c105082180fa06d,32,0x2a8033c0be012c024402f401e00650038062c036001001c2038802f80cd01e8034c041817e01420608080817102de032c045818402e005c80ba8179⟩, ⟨0x2800e505082180fa06d,37,0xbd004204dc054815f016405f0020803c009a008002d8190011603080bc0179031e033407a002501de02f8051005002fc028409a816a02d00320080817602e205bc0658184⟩, ⟨0x1ca0a104301f40da02d,40,0x6400c405e802b026e017804d80a902be02c80be004101e803bc051013502ec05c40b780cb027e05080bc81780184033405f008b0308016c0c8016a02d00320080816902d605b80a20191⟩, ⟨0xde06d984b80e907282180c2059,14,0x358065017a04a809c00cd026a04040b8816f019605c00b90175⟩, ⟨0x7201d00e506c03541920a1,4,0x19e048807a00d3⟩, ⟨0xde009704400ff07403941c00d505082180c2059,18,0x8d812e01ce005005e806c003401ac032819402c605500668083020205c00b90175⟩, ⟨0x1ca0a104301f40da049,45,0x79014c01b80b0010f02c8043808d811802cc04b80738012002802f4036001a00d603d0051008302e205bc065803b02d605b80640101032a064c0bc003c0324022c06100cd017c05e40a20191030806080bf00a1⟩, ⟨0x11083b01d00e506a831016a0ad,3,0x42808c810c⟩, ⟨0xe505082180fa06d,57,0xb0054003401c0012009003a408c019701c0031c0ab0153032804880328196018c05400a701950326013401d803c032405c00b9005b02d605d40c8008b018405b80bc0179028205100a10191030805a80b400c80202033406a80be017e028802800a0010605f80508182⟩, ⟨0x37802210f803fc1d00a205082180fa06d,18,0x5480a3013005d80490171013405bc07d00c901e803bc04f80a2033002d409e80b6⟩, ⟨0x3580ec056828c11802c,3,0xd807f80fb⟩, ⟨0x378022107f83a01920a205082180fa06d,30,0x91807300ec0338069007802aa02480b88161013405bc0cc80fa019203d006980d5013e0288041817e014206080cc017202ea02d409e80b6⟩, ⟨0xde009704420ff07403801920a104301f40da061,21,0x14401700438010001c02cc013400800e100ae03900770106033602d409e8025016c01400bf00a1⟩, ⟨0x11083f81f80a3,3,0x4e80828103⟩, ⟨0x25c11083f01d80ad055028413802c,9,0xf001d204600858039006c03540a70150⟩, ⟨0x6f004b822107403801920a104301f40da061,29,0xea01b601f806b813a0188045006a019e007605f006300c8033a067005f80a2010605f8050807f030405ac0b6817002e405d40ad815d⟩, ⟨0x378025c11083a01920a104301f40da061,20,0x306051002b013e033600c00830091002603d4078819f019a009405f80a100a005c00b90175⟩, ⟨0x6b204001f0074033018e0a205082180fa06d,28,0x1c4047c06280cc026403e00938131015602b005680a9016202580b5007800f205c40b4007602de032006480f401de02fc0510198⟩, ⟨0x1bc012e028c14208604001c80c203c,18,0xa200b8021c008000e0166009a0040070805701e4039007a80b5020c0414012817e⟩, ⟨0x378025c07403801800a104301f40da061,68,0x18c0008024025a0184035006900e401940d0015802ae0548013015f006002a40b380a3016801d804b8062013000a403c00960134051c0bb8133028a04fc0a3013d028605100a1004c00400134022805a019a03d001280d501de02fc051008402fc06600b8017202ea05a80b400c802ec05c40b780c90344014005080b6⟩, ⟨0x1bc012e03a01c00a104301f40da061,5,0xe10316038802f81a3⟩, ⟨0xde009701d00a104301f40da061,40,0xba04680b18144025e06800260183010002f403280170060006c00e006c00b40240048801301c603c40d2016a02d005bc06400c90344033401280b6017e01400bf00a1030405c00b90175⟩, ⟨0x1bc007403241440a104301f40da061,17,0xcf0242055003b017c019203d0069808302fc02840c1017202ea00f401e01a5⟩, ⟨0xde003a014208603e81b40c2019,56,0x25e03700ae013a02b403b406f812502a60550074006f019e03ac09080a500ee028c0410171013a04200830103020403fc07d81a600cc02d405e80b70034006c00e00cd01e8034c06a80b6013e02fc051008302fc02840c1019802e005c80ba8115007a010401e01a5⟩, ⟨0x6f001d00a104301f40da061,31,0x27805a80ab016e02c4035809600ca057c0b881a602f805bc08300e501c800400d38041008000f00d2817002e405d407a00b6013e05f80508198⟩, ⟨0x6f5f538198064028814208604001840b803c,37,0xe0022001c06f0008003a012801e001e00960134027802200400168040002401cc0388009806a00d201b000d006502da034c012808302fc05100a4016f019205a80b400c8⟩, ⟨0xd7a87c01fe0e807202840fa06d,8,0x16602a404c009502e803d007780a2⟩, ⟨0x11003a01440a104301f40da061,25,0x1a10242034006781a902e005c80d5016502be05500a580f401a60140042008302fc02840c1019802f2030c0d400be⟩, ⟨0x1b0b0f803fc1d00a103e81b40cc04d,7,0x24c054807800f203d007780a2⟩, ⟨0x12e05801fe0e807383601aa0cd06482bc14208003681840b804c,25,0x167021c01f008680240086021403d014f02b201ec093015300de033c090807101e8034c01280d601aa028808b8044⟩, ⟨0xdebebd04b822107f83a01c80d505782b41440a104b021810006d030817009803c,25,0xdd01000570035014a025a01940d48075035a01d807a00a2010605f80a4016f0192055c0ad00f9027604f40b80172⟩, ⟨0xd7a03a01440a104301f40da061,55,0x168011011600a20108086810e029e059c0af00b4035801e40d700d80088045c062011301a8067801d816b02da05c00b9002501ac02fc05100a100a002100c1014402f205c40b780c902d405a0064014d018c00f00be009a01f206ac0cc013b027a030c0d400be⟩, ⟨0x3a01440a104301f40da061,52,0xe0014802a008f00400474088004f00fa04f004e010e02c8006c00e016601660580036001001c2026003c01aa01cc02540b98174035e00f00be01ab02de0324069802501aa027c0510050010605f8050807f030406600a20179027a030c0d400be⟩, ⟨0x7c41d80e806c03541460a1043013009002c,18,0x9080cf00ec00d401b819a01e8034c06a80ef01f603fc0b90107029c057c0aa8161⟩, ⟨0x358e1f10a003fc1d00e406c035419a0c005182000f007002b0120078020,19,0x448029817a0040013c03e8104017402c00b8807f020405c00b9010702aa05840b20160⟩, ⟨0xf885001fe0e807203601aa0cd0518284100078038015809003c,12,0x242033c034016f036403d0069802501e404180aa8161⟩, ⟨0x1f10a003fc1d00a305082180fa0780368158098048,27,0xbc017018300a801d80d980410362034c01280a200a0020c0bf00a10304066007d80fc01e405c8083801001c804180a60162⟩, ⟨0x7c41d00a104301f40da061,41,0x110002c00cc0100049021c00c001a8019024000e80cd003c007a01e40da014c029c05880af802501aa028802800c3017c05100bc81a801ea03c8070801c0036006800800e4020c06c00bf00a1⟩, ⟨0x5001fe0d5051828410c08003c012007802c,21,0x55021200800c00118021c00c000c8120007400f001280ef01f603f007a80f201c200400720106⟩, ⟨0x1d00a104301f40da061,38,0x30002c009e060c010006600ae02cc05200a9008206d80da801a003805c0008017201e403900838106020406c00a200c302f206a007a002501de02f8051005002fc02840c10198⟩, ⟨0x2800e906002a414608604001e0078020,5,0x550040044402780fe⟩, ⟨0xd4e05c01d20c004302000fa078030812008002d,6,0x95803e00aa014c02b809b⟩, ⟨0x37afa9c12c09202800e9060021810007d030816407802d0100064018008,12,0x3a000c00500490018006001100200372052400e001a⟩, ⟨0x6d94490140074830014608603e81b40c20590168080032008,19,0x4ac03380b201fa06e8004811502ce04380dc00a100a005c00b901070038006805a0041⟩, ⟨0x4900e9072030014608603e81b40c20590168080032008,13,0x12b00ce02c805d81440376010404e8102013e040c00e001a⟩, ⟨0x24807483901800a304301f40da06102c8080032008,6,0x7f0034021c00c001d01bc⟩, ⟨0x1460a104301f40da061,12,0x37a001800800e101e40390083002502fc02840cc01b7⟩, ⟨0x1b0b12c09201d20e406002180fa06d0308164040019,15,0x6e80a20170018005c804b00950012010008a803c02cc02840280004⟩, ⟨0x30014208603e81b40c2019,31,0x2f409601790288008002d006502e005c8073004e01c206fc066802500a006600870064003405c40b780c902d405a006401be036e00700bf00a1⟩, ⟨0x14208603e81b40c2019,34,0xd48170015403000b9014b0128025804a817c0082010001e016601c203880e0010e00c8006800e0050010805f80508198036e05c40b780c902d405a006401be⟩, ⟨0xa104301f40da061,44,0x12804ac01081a90162030000f814b012c00a00be00410080045401e0166005604380b4805e02d601680b6817002e403980710010002807040b5017102d005bc06400c9037c026c0db8025014201400420198⟩, ⟨0xa104301f40da018,18,0x43804002e200f00b780230302051007280e2011600400098014004a02840cc01c2⟩, ⟨0x1b0b0a003a41800a104301f40da02d,26,0x15805e030605a402d016b02d405b40b4010002e003d80588172010e025804a80410080009405f80a100a006600e101c3⟩, ⟨0x25c12405001d20c005082180fa06d,17,0x98015002540b9017000b405a80b400f6021c06040b30023004a02840cc01c2⟩, ⟨0x12405001d20c005082180fa06d,17,0x2d009e05a00c1802002d401700b6016f02e2071001e01c5004a028402801c3⟩, ⟨0x9201d20c005082180fa06d,18,0xb3003c021c010002f009602e205bc07b8057011605dc0bc0144038c03340cc01c2⟩, ⟨0x1d20c005082180fa06d,14,0x1001440302022c071804e01c2071c012805002fc02840cc01c2⟩, ⟨0xc105082180fa06d,13,0x400078021c0c5817101c205bc07880e200be03cc0cc01c2⟩]
def os : List (Nat × Nat) := [(392,0xdeb85001ca0c005082180fa06d), (393,0xd6487e02e00e506c035418208003e81e00c2056), (394,0x2200b803941820a104301f40da061), (395,0x4b8248070030410c040), (396,0xb803941820a104301f40da061), (397,0x348012808003fc1e20ec07283801820b805082180e0067), (398,0x36cf9e80f804a02000f107603941a00cd04301c0070024), (399,0x6f5c2800e505082180fa06d), (400,0x6f581ca0c105082180fa06d), (401,0x2800e505082180fa06d), (402,0x1ca0a104301f40da02d), (403,0xde06d984b80e907282180c2059), (404,0x7201d00e506c03541920a1), (405,0xde009704400ff07403941c00d505082180c2059), (406,0x1ca0a104301f40da049), (407,0x11083b01d00e506a831016a0ad), (408,0xe505082180fa06d), (409,0x37802210f803fc1d00a205082180fa06d), (410,0x3580ec056828c11802c), (411,0x378022107f83a01920a205082180fa06d), (412,0xde009704420ff07403801920a104301f40da061), (413,0x11083f81f80a3), (414,0x25c11083f01d80ad055028413802c), (415,0x6f004b822107403801920a104301f40da061), (416,0x378025c11083a01920a104301f40da061), (417,0x6b204001f0074033018e0a205082180fa06d), (418,0x1bc012e028c14208604001c80c203c), (419,0x378025c07403801800a104301f40da061), (420,0x1bc012e03a01c00a104301f40da061), (421,0xde009701d00a104301f40da061), (422,0x1bc007403241440a104301f40da061), (423,0xde003a014208603e81b40c2019), (424,0x6f001d00a104301f40da061), (425,0x6f5f538198064028814208604001840b803c), (426,0xd7a87c01fe0e807202840fa06d), (427,0x11003a01440a104301f40da061), (428,0x1b0b0f803fc1d00a103e81b40cc04d), (429,0x12e05801fe0e807383601aa0cd06482bc14208003681840b804c), (430,0xdebebd04b822107f83a01c80d505782b41440a104b021810006d030817009803c), (431,0xd7a03a01440a104301f40da061), (432,0x3a01440a104301f40da061), (433,0x7c41d80e806c03541460a1043013009002c), (434,0x358e1f10a003fc1d00e406c035419a0c005182000f007002b0120078020), (435,0xf885001fe0e807203601aa0cd0518284100078038015809003c), (436,0x1f10a003fc1d00a305082180fa0780368158098048), (437,0x7c41d00a104301f40da061), (438,0x5001fe0d5051828410c08003c012007802c), (439,0x1d00a104301f40da061), (440,0x2800e906002a414608604001e0078020), (441,0xd4e05c01d20c004302000fa078030812008002d), (442,0x37afa9c12c09202800e9060021810007d030816407802d0100064018008), (443,0x6d94490140074830014608603e81b40c20590168080032008), (444,0x4900e9072030014608603e81b40c20590168080032008), (445,0x24807483901800a304301f40da06102c8080032008), (446,0x1460a104301f40da061), (447,0x1b0b12c09201d20e406002180fa06d0308164040019), (448,0x30014208603e81b40c2019), (449,0x14208603e81b40c2019), (450,0xa104301f40da061), (451,0xa104301f40da018), (452,0x1b0b0a003a41800a104301f40da02d), (453,0x25c12405001d20c005082180fa06d), (454,0x12405001d20c005082180fa06d), (455,0x9201d20c005082180fa06d), (456,0x1d20c005082180fa06d), (457,0xc105082180fa06d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 392 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3a71d20e7a6f73789b94dc46e036d9b68d906ab32598d4bd45d62e596e0b5c5ad2d61544a9e544287941ca024d125f12e49704a123611707ca3c31de8ea47343711a80d306883031800bf05b82a114188ac41a20a0f0074828213407903801b60d505182840ea047 else (if page<2 then 0x667b2e995cc81623b059794bbe5d52ea1730b8c5c52dfd6dcb6d5b62d6d610b035812bcd5c2ac155e2aed572ab754b29f548aa34519a8b945a9e14efa7793b89d94c7a63930e9624aea5692ae93a49224652108cc45ca2b50de86b4132054fd67dd3d09e80ea4750 else 0x7f33f91f9efce7e13f05f7efb37d8be55f24f687b33d95ec4f5a7ab3d45ea0f4e7a6bcf5e46f09782bc05de2ed4766baf1d74eb9756ba95d46ea074bb9d9ca2e4672138f5c78e3570b3835bf8def6f736c1b5eda16a53525a90d3c6943489a34d11684b3599aacd4)) else (if page<5 then (if page<4 then 0x99ccce266d33599a4cc66573299904c7e63d31698a4c4a62330f9844c1e5d12ca964cb165852bc954ca0650127e93ec9f24e126392849324892418fe47ba3c71d68eac71e3111668a544fa27b13989a44ce06b032818408203501980ac04e01affe7f63fadfd4fe7 else 0xb03578ebaf5cfae1d6e6b655acad5d662b2b594ac7d636b07569ab3556ea3b51ba8c5452a27512a7e53b29d74dca6dd3529a14ada56529e90f481a3e51c289943da1150727ef3f39f8cf627a13cf9e0ced27373799bc4d7e6a73529a8cd3a69934b9a54d26691347) else (if page<6 then 0xc88e42f209903c7e6032f977cabe45f1af897c3be15f02f7f7bebdedef2f777b9bdc5edef6d7b5bd4de8ef3d79abcc5e2ef15789bc3de1aec9759baa5d3ae8f742b9e5ceae73736b9adcaae49719b7f5be6de76f1b6edb72d6b69cb4d5966ca764ab24591ac4f60a else 0xc9b64d7269932c98e49b239918))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 58, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6092 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 378) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6092 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6092) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank76575) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg378 : ∀ k : Fin 1, 6092 ≤ seedRef (378+k.val) ∧ seedRef (378+k.val) < 6159 ∧ seedMask (378+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (378+k.val)-6092) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 378 ≤ i) (hi : i < 379) : 6092 ≤ seedRef (i) ∧ seedRef (i) < 6159 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-6092) := by
  have h := origin1Pg378 ⟨i-378,by omega⟩
  rw [show 378+(i-378)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6092 ≤ i) (hi : i < 6159) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-6092) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6092+(i-6092)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-6092) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg379 : ∀ k : Fin 13, 6395 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 6455 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (379+k.val)-6395) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 392) : 6395 ≤ seedRef (i) ∧ seedRef (i) < 6455 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6395) := by
  have h := origin6Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6395 ≤ i) (hi : i < 6455) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6395) := by
  simpa only [show 6395+(i-6395)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6395) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6455, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs378 : i < 378
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs379 : i < 379
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 66 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 2, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<66) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<66) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.u25State7]
  by_cases h : i<6455
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6455 < 66 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6455) hj
    change Sat f (wantedMask (i-6455))
    rw [q]
    exact outGood f good _ hj
