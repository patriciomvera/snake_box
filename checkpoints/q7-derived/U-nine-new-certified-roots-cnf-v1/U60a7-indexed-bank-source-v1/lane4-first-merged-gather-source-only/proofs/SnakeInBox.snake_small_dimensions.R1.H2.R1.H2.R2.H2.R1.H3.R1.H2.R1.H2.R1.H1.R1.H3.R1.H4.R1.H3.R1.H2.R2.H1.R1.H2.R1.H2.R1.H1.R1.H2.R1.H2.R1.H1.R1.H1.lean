import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x24c00c004, 0x37afb2312c01600a004901680a4010005, 0x11c04e007, 0x37ae0a804c01e40d005801680a404402000c8048014008, 0x8c02600b002000c8058028008, 0x37af9ba02800c005a02000f806402e008, 0xdebe6e813005802381100720350168080032008, 0x6f5f37409804301600a00380180080032008, 0x19ba08c026010c05801c00d4032008, 0x94029c14a06801800a4048008, 0x4a015006801b80a4048008, 0x2500a8038812406a03001680a404c008, 0x9402a00f206801a80b4052008, 0x6f5f3740e004c021810006102c0140070008, 0xcdd89202500a803c8194070008, 0x5200b00500248118088008, 0x5200ce0580280124088008, 0x5200d00580280124088008, 0x5200e206802c0124088008, 0x5200d0058028012408c008, 0x35eba9d0a403c41da0ad0340160092008, 0xa204c0218052009, 0xcdd026010c009, 0x7600b, 0x337400b, 0xdeb81f40c2035010007403200c, 0xcdd00b403c00d, 0x5681b405a00d, 0xa200d, 0x76013, 0x3374013, 0xdebe6e83980ec068033413008c04301600ae04c01a80b4032014, 0x1c80d4032015, 0x19bc04c0218076018, 0x19e8051026010c018, 0xcdd026010c018, 0x19ba08c026010c06102b80e0040019, 0xb0038010006102e0124040019, 0xcdd0218042019, 0x4a015006801a80b4052019, 0x1c80dc06a019, 0x3c80e406e019, 0x5e0100079034015c06e019, 0x66e82c0118070026010c0800308124070019, 0xb0038010007d03081540a0019, 0xcdd021803c01c, 0xcde663c03c01c, 0x6f5c0c205501a80b404001d, 0x7601d, 0x7601f, 0xb0038010007d030816009a020, 0xb0038010006102c015c09e020, 0xb0038010007f030816009e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x36ce16007903800e407103081700b0020, 0x1a9d0b003801ac0ce04001840b0020, 0xa2021, 0xdb303081740a804300e8050022, 0xcf466ec144022, 0x66f4144022, 0x3482023, 0x1a80b4052025, 0x14a025, 0x66ec150028, 0x1b0bd4d84b01e20ed05680ec05a029, 0x960062029, 0x3c80e406e029, 0x1a4103901a4092029, 0xd9181a4092029, 0x348207903901a80d2029, 0x4ba02c, 0x10007883b01d00d006102f01700b505802b414808c04301c006802d, 0x43a1b406102e016a0ad055821806802d, 0x1b9312408b02000f207883a81d00e106082e81700ad03c018008002d, 0x5c010007103701a009a02d, 0x5e82b411a02d, 0x7682f415a02d, 0xa804c8258124013809802e, 0x5f82bc14e02f, 0xb802000e206e03601a00a0030, 0x7881c40d2031, 0xa800e2031, 0x2000e506082f01700b5050024c080034, 0x6d01780b805a8290126034, 0xda03d01780b805a82c8128034, 0x3e81b40ca03f01f00e406a02f01700b50590270130034, 0x6854168034, 0x4ca034, 0x66e823009804301e40b0035, 0x685416c036, 0x66e823009804301840aa038, 0x34821c008002e81700b5056828008003a, 0xd2084001d00c205d01c00ac054027013009003a, 0x1a4106402e809003a, 0x19bb064030809003a, 0x1a41064030809003a, 0x358fa4106b03080ac03a, 0x3593ac7d2083e41b20c9030817c0ba03a, 0x1b0bd20e8fc1f00c205d01c40d203a, 0x6c2f58f9bb07802180e003a, 0x3617a4107c03c80f003a, 0x1a9cd20830817403a, 0x36cdb0bd2083a817403a, 0x1a41d1f83ac17403a, 0x3616055024811c08a03b, 0xd603b, 0xdb283c00e003b, 0xe603b, 0xdc983e00f003b, 0x66e810c03b, 0x1b0bcf466ec10c03b, 0xd8583e419203b, 0x6e4c1d603b, 0x6e4c1e603b, 0x35ea03b, 0x367203b, 0x35ea2480e003801820b805001f00f0040, 0x8003081820bb051028010c040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x7002000c105f02f0170040, 0x960182041, 0x18a045, 0x35eba4107603a01b80d80508150098048, 0x1a410640308174048, 0x1a9cd208320184048, 0x1840a2049, 0x1c40a2049, 0x348207203881a80d2049, 0x348207903901a80d2049, 0xa804c825812402b809c04c, 0x7301d80dc068033411604c, 0xe603b01a00cd065031011804c, 0x11083b01a00ce066831011804c, 0xe603b01b80d0066831011804c, 0x11083b01b80d0067033411804c, 0xd646a6c19804c, 0x6a7419804c, 0x15009904b024807883bc1ce04c, 0x1af5cdd05801c008604001840b004d, 0x6a7419c04e, 0x1840a204f, 0x1c40a204f, 0x3374160070026010007d03081600aa050, 0x1b67d85ea774822480f805c02000f207883b01d00e106803101820ba05c023010007203881a00c0050, 0x12405c010007103701b00d0050, 0x1a9d12407c039817008003c41d80e807083401920b004001c40d0050, 0xdb3ec8f61625807802000d0050, 0x1c40c2051, 0x7881c40d2051, 0x1a2051, 0x6b242000f907403601a00c905c02200ac054, 0x1ac906c83240ac054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x3e81840ba055, 0x6bd7374086030817c0ba057, 0x1ba05d, 0x1be05f, 0x6d9f617a4108003e41e40f107403841b00ba05c02800e0060, 0x6c2f4822a112407c038010007883a01a00c105d02e0140060, 0x1af5d1f87802000d80678334140060, 0x6bd41c0060, 0xd916c2c1c0060, 0x353a2480b805301aa0c906281f40e2061, 0x9601c2061, 0x6bd41c8064, 0x6bd41cc066, 0x5c01e008003881b80d8068, 0x348207903901c40d4069, 0x1d2069, 0x36460f107503a419206a, 0x364606b, 0x1da06d, 0x1de06f, 0x1b0bd7ae90747e1f008003e41e20e806802e815a070, 0x12c07c02000f10740334160070, 0x7c02000f107703b01a0070, 0x6d9c1e0070, 0x542070, 0x7883b41d2071, 0xa801e2071, 0x1b6707e03c80f8072, 0x3646073, 0xdc983cc10c078, 0x6d9c1f0078, 0x1f2079, 0x6bd41fe07c, 0x6bd41fc07e, 0x22d06803081600a20500248110086, 0x4520c80540260112086, 0x45a0c80540260112086, 0x4420c20510248114086, 0x21d06f03601ae0d20630278130086, 0x231061028813a086, 0x21d061028813e086, 0x6798144086, 0x66e8176086, 0x6e48184086, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x142089, 0x6c832418a089, 0x6c832418e089, 0x748364192089, 0x11e08b, 0x19608b, 0xd603b01780b005682a814808c, 0x33415a08d, 0x6b81dc0be05782a814c08e, 0x33c15e08f, 0x12e093, 0x166093, 0x36c0e705f02e016e093, 0x19406a0270130095, 0x7583a40ff073835c19e096, 0x492098, 0x70837419a09d, 0x3841820a1, 0x8841e40ea07303901840a2, 0x150039416a0a5, 0x9741da0a5, 0x8881ec0ee074039c18c0a6, 0x7382dc15e0a7, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x7e830417a0ad, 0x76839419a0ad, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7883b41ca0ad, 0x35eba3f07883b41cc0ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x77839c19e0af, 0xf804001e20ee07603a01a00b0, 0x1820b1, 0x6c816c0b3, 0x4420fc07b839c1740b7, 0x7f830417e0b7, 0x7c83dc1ae0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x1b0bd2083f81f80ba, 0x36460bb, 0x3fc1de0bf, 0x6a6b4820c2, 0x6b833c1920c7, 0x73833c1920c7, 0x7201d00d706a833c19a0c9, 0x3841a20c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x7883a41ca0c9, 0x7883a41ce0c9, 0xd7a83e41d20c9, 0x15009904b024807883bc1ce0cc, 0x3c41a20cd, 0x7083741aa0cd, 0x7e83841ba0cd, 0x3c41c20d1, 0x7481a80d3, 0x7083741b20d5, 0x7c83841b20d7, 0x7c83dc1ce0d7, 0x7f83e41ee0d7, 0x7c83dc1ea0d9, 0x6bd41cc0e4, 0x7e83e41ea0e5, 0x3bc1d20e7, 0xd7a83e41e20e9, 0x5420f0, 0x35ea0f3, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x4421ad, 0x4521af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4421cd, 0x4601cd, 0x4421d3, 0x43a1d7, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4441f9, 0x4501f9, 0x4601f9, 0x9704b0248, 0x34259e7, 0x34299e9, 0x347da13, 0x36c9a41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3645af5, 0x3671b23, 0x1bd7d9183c01000710340160092008, 0x1b93d9187e03c010007c83a01c20d806802e0140060, 0x37afb93d91ea6f47e0f0068830810007103401800b003a, 0x37afb93d9183c010007903881a00b0038, 0x6f5f37798e07803a8100071034016009203b, 0x1bd7d85e6f01e009804302000f207103401600a003b, 0x6f5c1820a90510218100058, 0x6c8c2f012805402000f206802c00a4032008, 0xdc9ec8c38210007c83a01c20d806802e0140060, 0x4001fe0f907403841b00d005f82e0140060, 0xdebe90410007203881a80d0058026812405a008, 0x34839ba0a401c80d406802c0134092008, 0x1b67d208a804b02480e005202000f207883041740b805001a00b00570260124074008, 0x35ea25812407c035810007883341780b505802a8118070, 0x1cc07883701a00cd06202b411804c, 0x1ac8d4d87301e20dc068031015a04c, 0xd20e6e82c00e0068830810c080030816009003a, 0x3617a14cdd84b025010007883041700a8051028010c03a, 0x4b010007883b019a0c206082e01440a004301c0076034, 0x25810007603081820b8056828814008c04301c408003b01a00c005a00c, 0xd9183e00d2029, 0x19e8054028810c028, 0x353a1c80b003a01c00d8068033419208804001840b0020, 0xdeb83081820a204c8218100058, 0x6f5f6479ba12c01c40d005802480b4052008, 0x22107f03e41e40ec06e034019a0c206082e816a0a20460218098034, 0xd85e6e84ba11808003e01e20e807083081820ba05c02d414409804301c00b0040, 0xe084001e40f107403841840ba05802b4144070, 0x1b230e084001e20e806802e815a070, 0x5c01e008003881a009a02d, 0x6c8c4ba2580b804a01e00ed06682bc10007103400bc052008, 0x1bd7d2003081820b80510218100058, 0x353b9e9110887435c10007f83f01e20e707083041740b705502380e206f, 0x6f5f53ba41cf4897444221d0f806b82000f107403841920c206082e81700a204c021810007103400d0040008, 0x1bd708003c41840c105c028810c08003881a00b0028]
def ts : List Step := [⟨0x690742b9ba12c052023010007883841840c105c028813008603c81c00d0058,42,0xa900d1011401240a801330240047402f0122024a048c056005c02be038c02b8059017603b803d004701c404e806c8141027e03e000b0068027a04ec06280b8015a050c0a1014000cc01b806300db⟩, ⟨0x6d9f483a15cdd096029011808003c41840c105c028813008603801a00c0058,31,0x5440a8006100bc042c08000a002c00448032816801b6028c07700e2027403640a0813f01f0005808a00b8015a050c0a1014000cc01b806300b4⟩, ⟨0x35ea2a0132096049016006082fc16e0800308160098020,6,0x1a0083017a03ac07880a6⟩, ⟨0x6a7439016007403801a00cd064822010006102c01580a8020,3,0x2640ad8140⟩, ⟨0x6f5f483a15cdd09602000f107403081820b804c021810007903801a00c2058,36,0x11c0174015800d00b600a8014805a02d401e40b0811b00f400580130023028602d0082808a011802980a101400232019803700c600b0038c02b8059022a038809d00d9⟩, ⟨0x6f5f483a15cdd09602000f107503081820b804c021810007903801a00c2058,43,0x49c03c812c02d4054c02d007b00520278008802b004a01fc02f00ac02d8038c02b805800b2045408c007a002c009801180ad028602d008280d101140230053014202800464033006e018c038809d00d9⟩, ⟨0xd20e8544b02220e406d03641940b004001f20f106483081820ba05c027013008604001c00c205802600e8068020,46,0x278083009c037c087003301f40154030803801ae03fc07f008b01de056c087816a0194037403c805c0090038c02b805801dc01e8023813f01f002d005300d101cc058408901050114050c0a1014000cc038809d00d9⟩, ⟨0x37afa41d0ae6e84b02220fc07303901b40d906502000f907883241840c105c027013008604001c00c2058,33,0xf401fe03c8030805a003e00a0010000802dc0454023813f01f000580130023020a0344073008a0118029808c80e20274036408901420280019803700c6⟩, ⟨0xdeb84001e20c206082e014408604001a00b0028,63,0x21c03d809e0022009403f805e02de04e0061812a0256048008f811c026404cc09a8134026202c0089006502da0398068810501140230053016902ce045408c011901c404e806c80e1028204fc07c013c02b40058013002302b800e801e8068027a04ec062811402840500033006e018c01000a58164⟩, ⟨0xd7a888844217007803b41d00cd06302e816e0af05682000e2068,9,0xe001be02bc078010f0152039c07280ae⟩, ⟨0xdeb84001840c105c028810c08003c81a00b0028,81,0xd60182043c06780dd010a03400b880cc019603340510049025e04840958120023a032409201260244048c06980eb00b4017007180830052015c02c014800b204f409d80c501dc045403d00c702780568011811300c0051400b0097011a023c068808a02c4011c08d00e2027403640ae00db0146025404a0141027e03e00a180e1016605c001d003d02840500033006e018c01000a58164⟩, ⟨0x6f5c2000c206082e014408604001a00b0028,42,0x7a814e01c801e003b814d0200040c032817201b6028c04a809700c002500a280b302e001e806380e2027403640708141027e03e000b015c007400f40a1811402840500033006e018c01000a58164⟩, ⟨0xdc9ec2f5eba4115089202000f907883a81d00c906082e81700ad03c018008002d,13,0x132026e02840a3014d025e040006d804a0146050c08a00fd⟩, ⟨0xdeb87002000f907603701b00d006103041700a204302000c20580280120068028,36,0x2bc02f0094002c02b601f0065005c00ae01e809e015a004c008c08a00ab02e60180068808a011802980a101400232019803700c600800590071013a01b20570070814b⟩, ⟨0x1bd70e004001f20ec06e03601a00c206082e014408604001e00c20580280120060028,34,0x3a807c003200bc00d002d000a00100100175022a01e8023813a01b202ac0b98007002c0098011815c0118029807081420280019803700c60080052c0b20119⟩, ⟨0xdeb84001e20c206082e014408604001c40b0028,67,0x42406100fb01f203100948088025a0488092812302ec018407300d100c4027404f808a013c00d80460037014c05d007e8060012c0204055005100c602d808c807a018e011c071013a01b203840a0813f01f00098011815c007400f4034013d0276031408a00b8015a050c0a1014000cc01b80630040029605900558173⟩, ⟨0x3483a15cdd04602000f107403841840c105c02b414409804301c00b0040,24,0x1e2016807a80280010039002b807800ee01700b000db01dc050409f80f8002c008c08a01420280019803700c6⟩, ⟨0x1a41d0ae6e85402580e407002c011808003801a00c206082e013008604001e40d2058,33,0x16b0048016c014805a02d4032803c805c01c6018002b80580104016403d00e2027403640130023017002b40a180ab0114023005181420280019803700c6⟩, ⟨0x6f5c2000f106103041700a204302000b0028,81,0x15e00ae0360054000601a8004000780c100f6018404201530110027404f00360056009403f805e02de01940bc8138018604a8097012d0256048008f811c026404cc09a8134026004c40b080b101cc0344082808a0118028c0bc00b402ee03b808a8118023201e802380e2027403640708141027e03e009e015a002c0098011815c028604500a1014000cc01b80630040029605900558173⟩, ⟨0x3727b0bd7ae9042000f907403241820ba05c02b40c0040,11,0x3d40a700e400f001dc0a6810001f8036c0518143⟩, ⟨0x6f5c38010006103041700a204302000b0028,60,0x130024006500b700ee039c0268176008e014808980aa02aa0278045008c013a018801b0095006e02980bd8060010202b405580e202740364063807a01c20450013002302b802e00a18142023205000330063016605e801d003d027a04ec062814102e601b80630040029604fc07c0164⟩, ⟨0x37ae10006103041700a204302000b0028,55,0x44008780f50218043407a00f30272049c0be006100c4027401b0037012a02980bd80600102018c059817a015605cc05680b80228050c0a10140007401980130023018c01b8020013d0276031408c807a018e038809d00d902b803840a5803d028204fc07c0164⟩, ⟨0x1bd7d20e6e82000e806103041700a8051026010c0680300160074029,46,0x30810b02a202800b000b3016805740a800db015a02e002f00a3028605ec0a1006501720500033800300cc01a00130023018c007800c013d02760314077011800f4031c02380e202740364070803d028204fc07c0015⟩, ⟨0x1bd7d20e6ec2000f107403241840c105d02e01500a204c02181000710340180074029,60,0x2ca016806700430182003807a8054014e024807480ea01bc03a00570093007205980248133023c04ac0900122024a048c02e00e300ae003005d017b01dc045808d007a018e011c071013a01b2038400a813c007600f40338068027a04ec0628141027e03e006d8108014605080a00066⟩, ⟨0xdeb84001e20e806103041740b8051021810007103401800b003a,60,0x16000802b800000b802f809380c0026a04d004880d1011401ec00080130028053c009008000be05fc08400ee022c046008d007a008e038809d00d90084038400a813c007605f80be815c029600f40338068027a04ec0628141027e03e008a00b8015a050c06d80a3028405000330164⟩, ⟨0x6f5c2000e806103041740b8051021810007103401800b003a,73,0xec01a4043c00480dd007e0340024811e024004740758122024a048c0b180d300b401700718083009c010c02b80580290003005d00d1011a05ec045008f00c0058804a01450226060006d80a3028605080a0006700cc01a009e813b018a03b808b011a00f4031c02380e2027403640a0813f01f001080708015027800ec0bf017d02b8052c01e8164⟩, ⟨0x1b0b08003081820bb05102180c0040,4,0x1b6029003b00f6⟩, ⟨0x1bd708003a01840c105c028810c08003401800b003a,40,0xb403c400500f5007c039002b807800ee01700b000db014604500a1013c00c8050001d818100cc05f80770116008e038809d00d9007a00540be815c0304050409f80f802c801e8070814b⟩, ⟨0x353617009604001e20e807083081820b8056828810c08003881a008003b01a00c005a029,25,0x50003600700ac00d10112012c05780ed02100104077014200e604cc092807701c6015c09e006f028204fc03700db⟩, ⟨0x37ae10007403841840c105c028810c08003881a00b003b,41,0x3900060528036807000fc05240c20117023401e80710141027e03e00210015003a005c0370071018e00b80188030004e008401e003d02c8011c09d00d902b803840be814b022c05000a10073⟩, ⟨0xdeb84001d00c206082e014408604001a00c0058,37,0x16000d6061403b80e301b6015c052013c004e0510037802100e401b803a018301dc0458063804701c404e806c815c027c00f001e817d0304050409f80f802c801e8070814b⟩, ⟨0x3727a4108003a01840c105d02e015a0690300100074029,11,0x1800bd804502b2050c0a1014000cc050409f80f8⟩, ⟨0x6f5c2000e806103041700a204302000c0058,23,0x1c003e806d00880118036006a030e061806380e2027403640ae017d0304050409f80f802c801e8070814b⟩, ⟨0x1bd708003c41840c105c028810c08003881800b003a,70,0x2b005301aa041c06d010a017c0288043812f017e021809b012b0240047009301250246017007180d100ae022803d8156029e00480ae800c00bc02e805a80ac022404200770116022e046002380e20274036400a817d02b802ac0c4006700d004f409d80c5017002b40a180db014605080a000660304050409f80f800f403840a58164⟩, ⟨0xdeb84001840c105c028810c08003881800b003a,64,0x144033409780c8024c049403c00eb01a6016809e00830086008802c01480298003005d00d1011a040c045008f00c005880a38094028a044c0c480ee022c046808d80c7008e038809d00d9002a05f40ae00ab0310019c034013d027603140a180db014605080a000660304050409f80f800f403840a58164⟩, ⟨0x6f5c2000c206082e014408604001800b003a,57,0x10f00a6044405f00b2017e04cc093012500b8038c02b813c004400500a6000c00bc02e80560112021002cc0c500db015a028c0a181420280019c0330068027a04ec06280ee022c046008d804701c404e806c801502fa05700c10141027e03e00b2007a01c2052c0558188⟩, ⟨0x11083c81e20ea07483241840a2,3,0x3700810101⟩, ⟨0x1bd7d2088841e40f107503a41c20c2056828810007102c00ec05a008,24,0x20c02680aa0069011201ec009814f0024020003f018c021004600a0813f01f002ac035006c02800508039812b⟩, ⟨0xdebe9044420e907083081740a8051026010c0800388160076029,30,0x1c8003029401b4038007d0292063402380e2027403640708141027e03e000a80ab003a005c037007100e4031c010802e006200f001e8030⟩, ⟨0x37ae10006103041700a204302000c0058,56,0xa6037005f0104017e02c80ab818c0210010403580b4031c04cc0930125024601dc07180db00ae0160052013c004e0510037802100e401c40370074031602ac0c4018201dc045808b807a018e011c071013a01b20570070814b027c00f001e8141027e03e00b2017d⟩, ⟨0x36cfb0bd4ee9044901c00b8058029810007883a01c00c906082e81700ad05002000e206102c010005a020,27,0x21c09580a50262026c04500ed013800c807b80b701ea013402600e400f001dc077009e006a025408a00b8028605080a000fd⟩]
def os : List (Nat × Nat) := [(360,0x690742b9ba12c052023010007883841840c105c028813008603c81c00d0058), (361,0x6d9f483a15cdd096029011808003c41840c105c028813008603801a00c0058), (362,0x35ea2a0132096049016006082fc16e0800308160098020), (363,0x6a7439016007403801a00cd064822010006102c01580a8020), (364,0x6f5f483a15cdd09602000f107403081820b804c021810007903801a00c2058), (365,0x6f5f483a15cdd09602000f107503081820b804c021810007903801a00c2058), (366,0xd20e8544b02220e406d03641940b004001f20f106483081820ba05c027013008604001c00c205802600e8068020), (367,0x37afa41d0ae6e84b02220fc07303901b40d906502000f907883241840c105c027013008604001c00c2058), (368,0xdeb84001e20c206082e014408604001a00b0028), (369,0xd7a888844217007803b41d00cd06302e816e0af05682000e2068), (370,0xdeb84001840c105c028810c08003c81a00b0028), (371,0x6f5c2000c206082e014408604001a00b0028), (372,0xdc9ec2f5eba4115089202000f907883a81d00c906082e81700ad03c018008002d), (373,0xdeb87002000f907603701b00d006103041700a204302000c20580280120068028), (374,0x1bd70e004001f20ec06e03601a00c206082e014408604001e00c20580280120060028), (375,0xdeb84001e20c206082e014408604001c40b0028), (376,0x3483a15cdd04602000f107403841840c105c02b414409804301c00b0040), (377,0x1a41d0ae6e85402580e407002c011808003801a00c206082e013008604001e40d2058), (378,0x6f5c2000f106103041700a204302000b0028), (379,0x3727b0bd7ae9042000f907403241820ba05c02b40c0040), (380,0x6f5c38010006103041700a204302000b0028), (381,0x37ae10006103041700a204302000b0028), (382,0x1bd7d20e6e82000e806103041700a8051026010c0680300160074029), (383,0x1bd7d20e6ec2000f107403241840c105d02e01500a204c02181000710340180074029), (384,0xdeb84001e20e806103041740b8051021810007103401800b003a), (385,0x6f5c2000e806103041740b8051021810007103401800b003a), (386,0x1b0b08003081820bb05102180c0040), (387,0x1bd708003a01840c105c028810c08003401800b003a), (388,0x353617009604001e20e807083081820b8056828810c08003881a008003b01a00c005a029), (389,0x37ae10007403841840c105c028810c08003881a00b003b), (390,0xdeb84001d00c206082e014408604001a00c0058), (391,0x3727a4108003a01840c105d02e015a0690300100074029), (392,0x6f5c2000e806103041700a204302000c0058), (393,0x1bd708003c41840c105c028810c08003881800b003a), (394,0xdeb84001840c105c028810c08003881800b003a), (395,0x6f5c2000c206082e014408604001800b003a), (396,0x11083c81e20ea07483241840a2), (397,0x1bd7d2088841e40f107503a41c20c2056828810007102c00ec05a008), (398,0xdebe9044420e907083081740a8051026010c0800388160076029), (399,0x37ae10006103041700a204302000c0058), (400,0x36cfb0bd4ee9044901c00b8058029810007883a01c00c906082e81700ad05002000e206102c010005a020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 360 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x42ea0f50267fc3fd9f14f6078e3c51e10f047793bc1dd8e286c83579a64d2466831a18c8c6062830617f8be65f12bc95dcaa24c6249922890a4102018fd877c3a31cd0de46c63471988cb865632a1920c6062e2fb17a0bb85da2d21610b0056029512b08e410200e else (if page<2 then 0x730395dcace4771237c5b4ed9b6cd35b1ac8d0f6873415a00cfb670b3819b0cd666ab34595cc9d64e326991cc8863c31998b4c4a624b121874c335f82ee572ab795bb2d656a0b3858d2c095f8aeb567a9f14daa6252228d543ca1d507a69930c9824a724f1246913 else 0x990cc6261d30897dcbe25c32ce95e4ae25652a3950ca5a4cb25a90e48564171eb8f2c7563a11bc8cc459a27112d89644221e90c8858429e0df05e829c14a093042817c062016fed7f53f91fb6fd77da3ec9f5af41799bcc5e60f0277bbbd9deaeed754ba09cfee61)) else (if page<4 then 0xbf9dfc6fdd7edbf45f36f99781bb5dd4ae8b729b93dc56e27712b76db96dc76dab6b5b36d996cab64db22d8f6c3b5edaeacfb66cb2fd95eca1607af856e2abb527a7453129874bea58526e905467a2cd14a887441a1f50d27c53e19ac4d5a69f3489a3cd0264f322 else (if page<5 then 0xd53ea97547aa2d50e9f34eba73d3969974c7a62d30e9834bfa5ed2568bb447a1bd0be83b41ba0bcfee7f33f79facfce7e33c79decec67533999a2ccd66172d992bc72635f1898a7c4ce21f0f1877c36e153093847c2260df05b826c07e037017806bfe5fe6fed7f4 else 0xf2e7947ca1e4ef18f8a3c3be1af0cf823bf3debef2f78fbb5dcbee1f687b0fd7bebb742fa0bd02e79f3579a5cd0e666f7b7bbbc5dc26df36b9ab2d566aab553aa8))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6841 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6841 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6841 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6841 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6841 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 5, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6841 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 325) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6841 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6841) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1.u60Bank39295) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg325 : ∀ k : Fin 1, 6967 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 7032 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (325+k.val)-6967) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 326) : 6967 ≤ seedRef (i) ∧ seedRef (i) < 7032 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-6967) := by
  have h := origin3Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6967 ≤ i) (hi : i < 7032) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-6967) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6967+(i-6967)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-6967) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg326 : ∀ k : Fin 2, 7032 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 7098 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (326+k.val)-7032) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 328) : 7032 ≤ seedRef (i) ∧ seedRef (i) < 7098 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-7032) := by
  have h := origin4Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7032 ≤ i) (hi : i < 7098) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-7032) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 7032+(i-7032)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-7032) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg328 : ∀ k : Fin 3, 7098 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 7152 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (328+k.val)-7098) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 331) : 7098 ≤ seedRef (i) ∧ seedRef (i) < 7152 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-7098) := by
  have h := origin5Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 7098 ≤ i) (hi : i < 7152) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-7098) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 7098+(i-7098)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-7098) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg331 : ∀ k : Fin 5, 7346 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 7418 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (331+k.val)-7346) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 336) : 7346 ≤ seedRef (i) ∧ seedRef (i) < 7418 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-7346) := by
  have h := origin9Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7346 ≤ i) (hi : i < 7418) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (i-7346) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 7346+(i-7346)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt9 (i-7346) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg336 : ∀ k : Fin 3, 7418 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 7481 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (336+k.val)-7418) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 339) : 7418 ≤ seedRef (i) ∧ seedRef (i) < 7481 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-7418) := by
  have h := origin10Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7418 ≤ i) (hi : i < 7481) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10) (i-7418) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 7418+(i-7418)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt10 (i-7418) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg339 : ∀ k : Fin 4, 7537 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 7599 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (339+k.val)-7537) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 343) : 7537 ≤ seedRef (i) ∧ seedRef (i) < 7599 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-7537) := by
  have h := origin12Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7537 ≤ i) (hi : i < 7599) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh12) (i-7537) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 7537+(i-7537)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt12 (i-7537) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg343 : ∀ k : Fin 6, 7599 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 7660 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (343+k.val)-7599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 349) : 7599 ≤ seedRef (i) ∧ seedRef (i) < 7660 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-7599) := by
  have h := origin13Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7599 ≤ i) (hi : i < 7660) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh13) (i-7599) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 7599+(i-7599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt13 (i-7599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg349 : ∀ k : Fin 6, 7660 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 7721 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (349+k.val)-7660) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 355) : 7660 ≤ seedRef (i) ∧ seedRef (i) < 7721 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (i)-7660) := by
  have h := origin14Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7660 ≤ i) (hi : i < 7721) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh14) (i-7660) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 7660+(i-7660)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt14 (i-7660) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg355 : ∀ k : Fin 5, 7721 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 7773 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (355+k.val)-7721) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 360) : 7721 ≤ seedRef (i) ∧ seedRef (i) < 7773 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh15) (seedRef (i)-7721) := by
  have h := origin15Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7721 ≤ i) (hi : i < 7773) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh15) (i-7721) := by
  simpa only [show 7721+(i-7721)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt15 (i-7721) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7773, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs336 : i < 336
  · by_cases hs326 : i < 326
    · by_cases hs325 : i < 325
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs328 : i < 328
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs331 : i < 331
        · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin5Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin9Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs343 : i < 343
    · by_cases hs339 : i < 339
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs349 : i < 349
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs355 : i < 355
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
theorem osLen : os.length = 41 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 41, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<41) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<41) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State16]
  by_cases h : i<7773
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7773 < 41 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7773) hj
    change Sat f (wantedMask (i-7773))
    rw [q]
    exact outGood f good _ hj
