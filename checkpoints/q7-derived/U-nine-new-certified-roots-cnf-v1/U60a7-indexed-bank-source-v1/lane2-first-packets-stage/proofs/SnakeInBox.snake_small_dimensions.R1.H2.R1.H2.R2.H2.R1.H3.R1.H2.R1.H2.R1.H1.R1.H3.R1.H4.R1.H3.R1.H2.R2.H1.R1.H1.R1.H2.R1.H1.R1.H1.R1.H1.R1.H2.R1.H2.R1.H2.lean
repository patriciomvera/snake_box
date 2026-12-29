import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0xdca69b800c004, 0x37ae098034016009204601c0064010005, 0xe806402a005, 0x97025806c01e00b4052005, 0xf806402e007, 0x2b806402e007, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x9402a00d003801800a4048008, 0x9402a00f206801a80b4052008, 0xa2009, 0x67a014400b, 0x353400b, 0x2a8074032015, 0x12a015, 0x3b815c08e017, 0x12e017, 0xcdd026010c018, 0x342d98e0618288130018, 0x3c80e4052019, 0xbc02000f2068033815c070019, 0xdca83e01000760340124082019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x54017804001e40e206d03401940b0019, 0x3c81840b2019, 0xd3766f331a0a201d008803c01c, 0x337998d04f027003c01c, 0xcdd663413c01e, 0x685b31c11806182600f205802b814405201f, 0xd3705001860c005d02b010007d03c80e8052020, 0xa2021, 0x3841440a103c80e4052022, 0x69bb31a0ac05100e8058022, 0xcf466ec144022, 0xd0b66f4144022, 0x186023, 0x3c80e406a029, 0x3c8104072029, 0x3c81a4092029, 0x2c4092029, 0x3c81a40ca029, 0x3c81a40ce029, 0x17009403c015007f03c81c40ce029, 0x3c81c40d2029, 0x7482a4112029, 0x6e54162029, 0x4ba02c, 0x1b95d3783c01b407f03c819405e02d, 0xa804fc26412c092009802e, 0xb803c010007103701b00d0030, 0xa2031, 0xd20684c168034, 0xd216854168034, 0x4ca034, 0xcdd046013008602c0144070035, 0x3c81d40aa035, 0xd20684c16c036, 0x3c81dc0ce037, 0xbc01f40f207403401840b0038, 0x5e00f207603a01a00b0038, 0x5e00fe07903a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x25c12401e40c0039, 0x3725a9ad3683680b403a, 0x1a6f07803680e003a, 0xd37690417403a, 0xd38690c17403a, 0x17603b, 0x34de03b, 0x372a03b, 0x1f40ea03d, 0x26412e09200c0040, 0x6904180040, 0xdca82040f2041, 0x3729a6d06d03200b4048, 0x69bc190048, 0x6a68190048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0xd6304001fe0f1070834019a0c3038018009c04c, 0x35ba1f10b003fc1dc0d0067833418608003c818409c04c, 0x8003fc1e20ec068033c19a0c305801c009c04c, 0x1ac8067033009c04c, 0x3729a6d06d03300b404c, 0x2000f1077034019a0c305802b40e004c, 0x1a6f11083b01b80d0062024810c04c, 0x3701b00d506803341920c4061826011004c, 0xe603701a00cd065031011804c, 0x75039819406e03601aa0d0066830c13004c, 0xe603c41a00cd065031015a04c, 0xa804fc26412c092015c04c, 0x15007841e20d0066832418604c, 0x7301fa0f1070833418604c, 0x7301d80dc066832818804c, 0xdcae9bc19804c, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x36159bccc683380b404e, 0xd6307381bc0d0065031811c04e, 0x7381e20d0067830c15e04e, 0xe703b81bc0d0067832818c04e, 0xd6569bc19c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x4fe04e, 0x1840a204f, 0x1c40a204f, 0x1c40c2051, 0x10107f830c0f2051, 0x7f8360186051, 0xd630330190051, 0x1a2051, 0x3729a6d06d03500b4054, 0xd7b69bc1a8054, 0xd7a6b1c1a8054, 0x6b701a8054, 0x1b0a06d03580b4056, 0xdcae9bc1ac056, 0xd7a6b741ac056, 0x3f81e40ee057, 0x5e010007903b01d00d0058, 0x1b2059, 0xd85e9bc1d40e006d01a80c005a, 0xd6e83a81cc0e407003680c005a, 0xd856b741b405a, 0x6bdc1b405a, 0x28810c05b, 0x6d981d40e607203800d4060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf003f41c20de06c0340140060, 0xf004001c20de06e0340140060, 0x11004001c20dc06c0324186060, 0xdca0380186060, 0xf004001c20dc06b835419e060, 0xd916c2c1c0060, 0xdca82040f2061, 0x9741c2061, 0x69bc1c2061, 0x1b95d85830c0cc064, 0xd9183a81c8064, 0xce065, 0x3e81e40ea065, 0x1b3907503980d4066, 0x3f81e40ee067, 0x1d2069, 0x34de06b, 0x372a06b, 0x1da06d, 0x1fc0ee06f, 0xf804001e20ec0740340160070, 0xf804001e20ee0760340160070, 0xdca03c0186070, 0xdb387c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x1b0b07803981c8070, 0x6d9c1e0070, 0x542070, 0xdca82040f2071, 0xa801e2071, 0x1ea075, 0x1ee077, 0x1f2079, 0x6e541f807c, 0x6f041fc07e, 0x186087, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x8c41a00b00500238118088, 0x3900d80680324186088, 0x3900e80680324186088, 0x11a089, 0x324152089, 0x748364192089, 0x970192089, 0x8741b40ba04f027012408a, 0x8c41b40ba04f027012408a, 0x8c41c20da05d028412408a, 0x18608b, 0x11e08d, 0x33413a08d, 0x33415a08d, 0x76837419a08d, 0x8c41bc0be050027c12c08e, 0x33c13e08f, 0x37c13e08f, 0x77837c19e08f, 0x186093, 0x3a80fd06c0354186094, 0x7501b80d806a8348188094, 0x7501e80dc06a8348188094, 0x7581c20de06b8324186096, 0x7581ec0d806b834818c096, 0xeb07481ec0f206f035c18c096, 0x8c01ec0f206f035c18c096, 0x7601f00d906b0350190098, 0x492098, 0x7e82f415a09d, 0x70837419a09d, 0x3bc0fe06f835819c09e, 0x7f82fc16e09f, 0x17609f, 0x70837c19e09f, 0x70837c1ae09f, 0x7f837c1ae09f, 0xcdd66341820a1, 0xcdd66341c20a1, 0x1860a3, 0x7a01f00e907303901900a8, 0x4b20a8, 0x7883a41920a9, 0x4ba0ac, 0x6082f416a0ad, 0xe603f41e20e106803341860ad, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0xa804fc26412c09201980ae, 0x7883bc19e0af, 0x15007c02000f107703a01c20b0, 0x7e83d41aa0b5, 0x8741fc0fc07903a81b40ba, 0x8841fc0fc07903a81b40ba, 0x8c01fc0fc07903a81b40ba, 0x1fa0bb, 0x1fe0bb, 0x6f5b7260bb, 0x372a0bb, 0x8a02000fd07a03b01b80bc, 0x8c02000fd07a03b01b80bc, 0x18a0c3, 0x18e0c3, 0x7501e80e106e03541920c3, 0x54025c0e403c41920c3, 0x1960c3, 0x1a60c3, 0x1b60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0xdca6c2c1e40c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x34d80c3, 0x35ea0c3, 0x6e536160c3, 0x3900e806c032418c0c4, 0x7083641aa0c9, 0x7083641ae0c9, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7e83c41da0cd, 0x70837c1ae0cf, 0x7f837c1ae0cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x7083641ae0d5, 0x7e83841ba0d5, 0x70837c1b20d7, 0x3f41da0dd, 0x4041fa0dd, 0x8083f41e20e1, 0xdca84041e20e1, 0xdeb6c2c1cc0e4, 0x3f41ea0ed, 0x5420f0, 0x6e541fc0fc, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae141, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x4621c1, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4461cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4461cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4421d3, 0x4381d5, 0x4421d5, 0x4441d5, 0x4501d5, 0x43a1d7, 0x4441d7, 0x4501d7, 0x4501d9, 0x4401df, 0x4401e1, 0x4461e1, 0x4501e1, 0x4401e9, 0x4581e9, 0x4401f1, 0x4581f1, 0x9704b0248, 0xa844b8248, 0x337598f, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x3481a15, 0x3485a17, 0x34dda43, 0x3535a6f, 0x36cda6f, 0x3729a6f, 0x37ada6f, 0x3539a71, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x35edacb, 0x3671b23, 0x3781b95, 0x37adbc1, 0x1fe0f106f034019e0cd06182b409c04c, 0x8003fc1c20dc068033c19a0c3050018009c04c, 0x1b9407f830c0f2051, 0x34dd9bccc7030c0aa03a00c805c02a00a, 0x35e80e106c83240ac054, 0x3fc1c20c303c81c40c0051, 0x1b0b08003b81a00cd064830c0e004c, 0xd38690438010006082e816a0ad054828008003a, 0x685b37411806182600f205802b81540a2029, 0x6a6c1fe0e106b035018609803c81800a2029, 0x1a9b07f03401860ad04e018009c04c, 0x10007883b01a00c906182c0152070, 0x1fa0f107083401920c305802b4152070, 0xd3788802000ec07083701a00cf064830c1600a004601c00c003a, 0xcdd046013008603c81600a2035, 0x19ba08c02600b005502880e003e019, 0x1a6f0700320186051, 0x1b95d378330190051, 0x1ac806603200c2051, 0xc304c01e40a2028, 0x34de24808083f81e00e106803241860790388138098029]
def ts : List Step := [⟨0x34de10006c830c15209803c81c40aa051,61,0x11f01dc057806e804c01c000dc0a380dc028c02a40140022004e010801200810082057c040007e0204020801300cd022e04740a68148008c03b00a7015002a403f802400a7005c05a80278054015a0554082811502b8021003a00f801ea021c05700d801ee03d80a8814f02940190034814c⟩, ⟨0x2000e106e03601a00c906182e8110060,9,0x8a027602e80908123016402ec06200f5⟩, ⟨0xd3784001860a904c01e40e2051,28,0xf405b0080816d016a01e004300ec009e0150082811502b8021003a00f801ea021c05700d801ee03d80a8814f02940190034814c⟩, ⟨0x69bc1e00c304c01e40e2051,42,0x1c0033001400c80188094028200b406d016e02d604500058078019a046008e014d010a01a4017016a009e01500388073015a057004200f801ea021c05700d801ee03d80a8814f029401d00aa814c⟩, ⟨0x34de0c304c01e40e2051,51,0x2a404080ed0100033803f01610204020806e008d024e050802d8062022202a0083016f020a02b408a815c00c8013c042002e014e01a4039805400e801e007b00ef018803dc07c00f5010e02b806c00cd02d404740a68155029805440a7814a⟩, ⟨0x34de24807f03841a00c906182c00e004c,38,0x6800c202c802c405f00b601b8023008100a2028202e8046813f02720368094805b02c40188082810600c2019005700ef017603100a580ec014c04540498111008803d4024014c⟩, ⟨0xd3783f41c20dc068033c19a0c906182c015a070,16,0x2c802e8092812901bc02f805d80c401d8024c088814c01c2011007a8048⟩, ⟨0x2000f1076034019e0c305802bc0e004e,5,0x140025c028003600e3⟩, ⟨0x1a6f06181e40d2029,12,0x12800b0015814c010a05440a7814a010e02b806c00f5⟩, ⟨0x34de25d07e83841920c304c01e40a204e,33,0x172020a038801c000a02e603680b180e101b800c40058078019a04600a68030014c05d00b50111008805c0024014c00e201b80a98086010e02b806c00f5⟩, ⟨0xd3783f81c20c906182600f2051,54,0x26804b008200e0040003a00fc00fc081008200f402280788113021c04ec05d013202c40484091812001b403c8021014102ea019c0b88111012601e005d80c4010c021c05700d8019a04740a680ec00600298022017001ea01200ba016a022a02b40aa814c⟩, ⟨0x1a6f07e83401920c305802a40e004c,16,0xb6048008780b302c4036c05a80ae01de031008300640298011007a8048⟩, ⟨0x69bc1fc0c906182600f2051,47,0x1b00950060024800e002f800a01b800c40a080da02ee01b8038806400e401a00418176022a002c03c00ef01e603e00a98086019a026c08c014d006005300428151029e052804380ae01b00298022017001ea01200ba016a⟩, ⟨0xd4d83fc1920c304c01e40c0051,15,0x5800808102010803d807b80f801ea021c05700d802d405440a78076⟩, ⟨0x34de0c906182600f2051,24,0x2140574037006400e401a00bc807502f001e00a98086029802140a8814f0294021c05700d8008805c007a8048⟩, ⟨0x12404001fe0f1070834019e0cd06182e81600700300138098029,27,0x30405780b9005e02fc06780e402b003680a000ba028204a8097012f01b801b406f81090214015c05d80c401e003cc07a80a6⟩, ⟨0x1a6f06182600f2051,53,0xbd016002e006180d3005e036404600a0014402e809f813d027404a4092005b00c40414083011502f601b8088805200a2014c0b40167009e05e80220170006003b00a6014b009001e007b00ef0176031007b8153010c021c05700d801ea02ac066816a⟩, ⟨0x1adccc705e02300fd07603341900c304c01fc0f205102600e803200a,30,0x93013300c6031c082007c02b4003c0548008000e00fc00b802900a0053c0a8800b004203bc07980f4004a05200a4817c004c036000a016a⟩, ⟨0x1b9507e83c419a0c806182600fe07903801800a204c,57,0xc70152003c066003f000e043404d00820118027c0450111028004f009c01340250049c031010501ae02100be81060016008403c00f601de03d007b80f801ea03ec04380ab0060045c08e815602aa00300a18014002400900a30147008a03b0024817c01b00098057016a⟩, ⟨0x1b95d6e87802000dc06a833c18609803c81800b0051,33,0x1f003c01fc069808f01fc05a80a40149022e05580aa8143011801e006b80fb004805180a3804501d801240be0026010803e007a8087015c036007b80f6⟩, ⟨0xdca83f41e20c806182600fe07903801800a204c,56,0xb001480bf813b0266031c086007b02b4003c0548008000e00fc088801700520210028015100ca01dc0bf000b004203d807780f401ee03e007a808702a403f801281480292045c08e815602aa00300a18014002400900a30147008a03b0024817c01b00098057016a⟩, ⟨0x6e541fa0c806182600fe07903801800a204c,70,0x64810b026a01f409880800154031c00b004d00f8012c0ad0011001e00e006e0008000e05940700113002e00a40be810500a001dc0a78151010a022005200a50300002c01080f601de03c007a00f701f003d404380ab019a00940a401490138045c08e815602aa00300a18014002400900a30147008a03b0024817c01b00098057016a⟩, ⟨0xdcaec2c1e00c303f81e40e206802c00e0060019,12,0x3400d004a009e0132010408e011d02ac05540538114⟩, ⟨0x1ac706e034019e0cd06182801300790300164098019,22,0x3d801800bc049408f013202740224083807f0032020807f008402a203e007a8087015c036007b80f6⟩, ⟨0x1b9507f032018609803c81800a204c,65,0x133024c031c03d8062015205680078182008000200038183020a035c042008502a201bc032814f00a000b8053807300a8060400a0012028600900060146028e047408b8045015a055808a80ec0092055401a800b004201e007b00ef01e803dc07c00f501f6021c057015201fc05a80128148029205f001300d8⟩, ⟨0x1fa0f807883841a00cf06683201860b00380180098029,29,0xbd016002e0061802f01b2034c050009f0118050009f013c017404940940127025204900880062020c041407480f60176031007b80f5⟩, ⟨0x6e5039a0fe07e03841b80c304c01e40a2049,51,0x80008010000c00f803e80a90216031c063007c02b4003c0040007023a045c0758043008e04d007301270248002c01080ef01e803e007e8029001a00500b50017002605100a78151010a03e407d0087015c03d40128026029005240be00d8⟩, ⟨0x1b9406182ec13809803c81600ae051,34,0x18001003a001800f80fb01a4001c004011701d6010c02380fd004200500098144029e054404280f901f4021c05700f5004a00980a4014902f803600b5000b⟩, ⟨0xdca03841b80c305d827013008e03c81600a204e,46,0x96013300d60318083810b00fa061c03e015a001e0020003811701d6010c023800b004201e007780f001e603d007e806a01f6003400a00130288053c0a8808501f203e804380ae01ea00940130148029205f006c016a⟩, ⟨0x6e501fc0fc070837018609803c8144098049,40,0xd6034c09580b901d0039c0c400bd017801740c3007801de02ec06200f001e603e002c80fd00d4014807d8017002605100a78151010a03e407d0087015c03d40128026029005240be00d8⟩, ⟨0x358c0fe07e03841a00cf06182e813804e,14,0x3580d3018204ac05c80e801ce02ec06200f001e603e007d00f5⟩, ⟨0x7f032018609803c81800a204c,48,0x2b40020003811701d6010c023818a00f2033c0818189030a005c00a0013028800340a7806a01420544015005200a802140470059009c03e40c2000b004201e007d00f501f603f404380ae015605a80128148029205f001300d8⟩, ⟨0x3f81900c304c01e40a204c,61,0x133024c031c03180e5020801ec0ad000f006c002000380390036005000901430048003008301460148051c08b8085008a05580a8811501d801240aa814f009c01400b4807400a6062c005802101ec03bc07980f401ee03d407e8087015c051407e015201fc05a80128148029205f001300d8⟩, ⟨0x32018609803c81840a204c,85,0xc00182034406580d5003c00ec03f8005007800540000094000802a804b804a008200f404d00d60146008001180dc013a015802d005702140290042815100de053c028009102d201d0039005300f003d807800f701f403d407d8087028a03f00a900fe00ea02b008b00300232046808d811d0022002008b815602aa008400a0012004805180a3804500920564075017c01b00098057016a0016020803b018c⟩, ⟨0x1fe0c304c01e40ae051,33,0x300000070003001f01f600940a401490286001c004011702ac05540108014002400900a30147008a01240ac80ea02f8036001300ae02d4002c0410076⟩, ⟨0xdca89904900ff06c835c1aa0d0067833418609603c81c00d00600270130092019,25,0xaa0194005802681370260012c096812b01b801b40ab810a014a0220084010b01ec03c007980f701f003e8055809c⟩, ⟨0x6c8c18606a,7,0x25804c009502a803d807b80f8⟩, ⟨0x3801900c304c01e40a204c,57,0x18f00e000a4029005400a001dc0a7807d00f80544048008400f003d807b80f801ea021c066803802ca00440ad0008000e020803b0021022e05580aa800b002805a800900ae028600900060146028e01140750025029005240be002601b001240c6818e032002700ac818c⟩, ⟨0x36140e106c830c0ac054,8,0x21601f003e808501ea021c05700d8⟩, ⟨0x6b182000ff07883841900c303801800a204c,6,0x29005500a001dc0a78078⟩, ⟨0x1900c304c01e40a204c,45,0x10b00fe01ec0a88193014806480ae0191031c06340ad0008000e00500090143004800300a30147022e01140ab004902aa02080ac807500ec03a80c6000b004203d805700f701fc05a80128148029205f001300d8⟩, ⟨0xd8583fc1c20c906182600f2051,33,0x15a0010001c0ad8082031c01d8005802101fc00940a40149022e044807b00f70018050c00a0012004805180a38045009203b007f817c01b00098057016a⟩, ⟨0x36160c304c01e40aa051,29,0xe0038001c0b300180016008407d80250290052408b811201ec03dc00a0012004805180a38045009203b007f817c01b00098057016a⟩, ⟨0x35b80fd06c03401920c304c02500a804c,12,0xba049c05a013400b80314082006600f8054407780f3⟩, ⟨0x34dd9ba07e83841a00c906182600a804c01d007802e015,30,0x4900b7011602c809d8122026c04dc06400d400fe065c0ad80060000000c00e001e01fc00940a40149004c036000900ae01ae03ec0078011⟩, ⟨0x1c809403601920c302880e0052024,10,0x4809a016a04000590035001601e007780f0⟩]
def os : List (Nat × Nat) := [(364,0x34de10006c830c15209803c81c40aa051), (365,0x2000e106e03601a00c906182e8110060), (366,0xd3784001860a904c01e40e2051), (367,0x69bc1e00c304c01e40e2051), (368,0x34de0c304c01e40e2051), (369,0x34de24807f03841a00c906182c00e004c), (370,0xd3783f41c20dc068033c19a0c906182c015a070), (371,0x2000f1076034019e0c305802bc0e004e), (372,0x1a6f06181e40d2029), (373,0x34de25d07e83841920c304c01e40a204e), (374,0xd3783f81c20c906182600f2051), (375,0x1a6f07e83401920c305802a40e004c), (376,0x69bc1fc0c906182600f2051), (377,0xd4d83fc1920c304c01e40c0051), (378,0x34de0c906182600f2051), (379,0x12404001fe0f1070834019e0cd06182e81600700300138098029), (380,0x1a6f06182600f2051), (381,0x1adccc705e02300fd07603341900c304c01fc0f205102600e803200a), (382,0x1b9507e83c419a0c806182600fe07903801800a204c), (383,0x1b95d6e87802000dc06a833c18609803c81800b0051), (384,0xdca83f41e20c806182600fe07903801800a204c), (385,0x6e541fa0c806182600fe07903801800a204c), (386,0xdcaec2c1e00c303f81e40e206802c00e0060019), (387,0x1ac706e034019e0cd06182801300790300164098019), (388,0x1b9507f032018609803c81800a204c), (389,0x1fa0f807883841a00cf06683201860b00380180098029), (390,0x6e5039a0fe07e03841b80c304c01e40a2049), (391,0x1b9406182ec13809803c81600ae051), (392,0xdca03841b80c305d827013008e03c81600a204e), (393,0x6e501fc0fc070837018609803c8144098049), (394,0x358c0fe07e03841a00cf06182e813804e), (395,0x7f032018609803c81800a204c), (396,0x3f81900c304c01e40a204c), (397,0x32018609803c81840a204c), (398,0x1fe0c304c01e40ae051), (399,0xdca89904900ff06c835c1aa0d0067833418609603c81c00d00600270130092019), (400,0x6c8c18606a), (401,0x3801900c304c01e40a204c), (402,0x36140e106c830c0ac054), (403,0x6b182000ff07883841900c303801800a204c), (404,0x1900c304c01e40a204c), (405,0xd8583fc1c20c906182600f2051), (406,0x36160c304c01e40aa051), (407,0x35b80fd06c03401920c304c02500a804c), (408,0x34dd9ba07e83841a00c906182600a804c01d007802e015), (409,0x1c809403601920c302880e0052024)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 364 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x453a29914889544321a50bc85942ba15900a7fe3cb1cf8e7870237b9bb4dd46e93739b74db06ba35716ecb585ab2bf15f0abc506273936893449223c11d88ea47323491848a84462110fb077e3b91c38d7050627e12908504161f20f486543260f4048816002e016 else (if page<2 then 0x5e52f21784bb25d82ebd754b965caae51720b7e5a52d2168ab445a12d0567cb3c59b2c395d2ae8572ab895c0adf56d2b655b0ad45672b21576ab2555aa95536a9654a2a4151ea5c52da9654b0a5752b29353b69ba4caa5e52d49654a5a3f11f68f947a23111528a8 else 0x79abcb5e46f197843bfddfcef977b3bd5dd6eda7673b35d4cea2750ba41c28e0e70437d1bdcdd56e1b701b7edba6dc36ddb5ad9e6cdb5e1ae6d696b43541a72d2168cb435a0ccf56703379994cbe65bb2d996acad65532a594ec85620b06182abf55f9afb97b6bd5)) else (if page<4 then 0x90fc87a43b21c90dc85e42d21590a484e42520d906482e41120590247723b51d48e9c72e3951c48e046fe3171678afc54a2a114b8a5451e27f13b893441a2050a3846420a0e106f836c19e0cd05a827c121ffcffa7e43f19f84fc07c1be01efef717af3d3de9cf3e else (if page<5 then 0xa79538e9c14dca6dd36a9a94caa62530e9834bea5ed2f29774b6a5a52ce9654b1a5852be95d4ada5652ae9554a9a51528293f49ea4850ce8574169fecea66eb3689aacd066813329974c165fb2fb97acbce5912c195dca965452a19504a6252b294949c9da4e7220 else 0xb14d89ebf55f8af15752ba75c4add56a6b3d599aca5642b07579ab8d5c2adf56dab45586ac155baa95546aa154faa75536a9954aaa4551ea8d542aa0d4fea7d53aa9cd442a1f4f5))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 23, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5474 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 343) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg343 : ∀ k : Fin 9, 5474 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 5525 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (343+k.val)-5474) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 352) : 5474 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5474) := by
  have h := origin1Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5474 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-5474) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5474+(i-5474)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-5474) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg352 : ∀ k : Fin 4, 5525 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 5571 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (352+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 356) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5571 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-5525) := by
  have h := origin2Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5571) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-5525) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg356 : ∀ k : Fin 6, 5571 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 5628 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (356+k.val)-5571) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 362) : 5571 ≤ seedRef (i) ∧ seedRef (i) < 5628 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5571) := by
  have h := origin3Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5571 ≤ i) (hi : i < 5628) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-5571) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5571+(i-5571)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-5571) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg362 : ∀ k : Fin 2, 5628 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 5674 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (362+k.val)-5628) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 364) : 5628 ≤ seedRef (i) ∧ seedRef (i) < 5674 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-5628) := by
  have h := origin4Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5628 ≤ i) (hi : i < 5674) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-5628) := by
  simpa only [show 5628+(i-5628)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-5628) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5674, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs352 : i < 352
  · by_cases hs343 : i < 343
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
  · by_cases hs356 : i < 356
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs362 : i < 362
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<46) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<46) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5]
  by_cases h : i<5674
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5674 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5674) hj
    change Sat f (wantedMask (i-5674))
    rw [q]
    exact outGood f good _ hj
