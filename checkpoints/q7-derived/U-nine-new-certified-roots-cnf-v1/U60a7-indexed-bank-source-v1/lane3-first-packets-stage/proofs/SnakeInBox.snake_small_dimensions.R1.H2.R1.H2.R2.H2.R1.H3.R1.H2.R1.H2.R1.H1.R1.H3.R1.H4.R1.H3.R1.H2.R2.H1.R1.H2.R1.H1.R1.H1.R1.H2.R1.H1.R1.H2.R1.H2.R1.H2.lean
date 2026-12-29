import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x3201740b602400e806c004, 0xe806402a005, 0x35e80d4066032008a005, 0x5c01e007, 0x7c01e007, 0x29011804c01e40b005002480a404402000c8048014008, 0x6f5c0a00300100038018008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x11804c01e40aa0380100074032008, 0x1bd704001e40ce0580280124070008, 0x5200d0058028012408c008, 0x5200d006502b8134092008, 0x5200d006102b813c092008, 0x5200d0067030815c092008, 0x66e8032009, 0x5480e4052009, 0x970092009, 0x14803401940c2057024811c02400a, 0x337400b, 0xdeb81f40b8035010007402800c, 0x6f5c0c205c01e007402800c, 0x7402a00d, 0x13403a00d, 0x11a00d, 0x6f5c0bc03e010007c02c00e, 0xbc03e00f, 0x3374013, 0x12a015, 0x17c03e017, 0x12e017, 0xcdd026010c018, 0xcc036014009904b0250110018, 0xcc03601700a004c8250110018, 0xcc03841b00b804c8250110018, 0x19ba070835c1aa0c305c0264110018, 0x3c80e4052019, 0x3c81840b2019, 0x920132019, 0xcdd663413801c, 0x3e810407a01d, 0x30817409a01d, 0x3e81840ba01d, 0x35e80d406601840ba01d, 0xcdd663413c01e, 0x3f80fc05e01f, 0x30817c09e01f, 0x30817c0ae01f, 0x50018008002080f0070020, 0xb002000c205e02e01600a0020, 0xb0038010006102f01700a0020, 0xcdd66340c2021, 0x3841440a103c80e4052022, 0xcf466ec144022, 0x186023, 0x4b2028, 0x12400e4062029, 0x1c4062029, 0x3c80e406a029, 0x3c80e406e029, 0x5e010007903a019c06e029, 0x3c8104072029, 0xbc02000f207603a01a0082029, 0x9702900790308124088029, 0x12405c0152080038819409a029, 0x19e715002c405c02c, 0x3e81c40da02d, 0xd0a679c15c02e, 0x3881bc0ce02f, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0x82031, 0x1a1305b02d006c034, 0x3535a4005d02d0074034, 0xd20684c168034, 0x3e810407a035, 0x3e81e40ea035, 0xd20684c16c036, 0x685416c036, 0x3c81dc0ce037, 0x3727a4106d01e40ca06102c0114074038, 0xbc01f40f207403401840b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x172039, 0x68fc1900c005d012008003a, 0x1a4106402e809003a, 0xd4d690417403a, 0x36ce03b, 0x7002000c105a8274132040, 0xd20e6e83800be05e02e0140040, 0x7002000c105e02e0140040, 0x2000e106f03701b00d006082f0170040, 0x6904180040, 0x2a8134092045, 0x328154092045, 0x1dc0ce047, 0x6a68190048, 0x3c81840b2049, 0xd20833018604c, 0x7301fa0f1070833418604c, 0x7301d80dc066832818804c, 0xd646a6c3980ec06e032818804c, 0x8b41d80dc067033418804c, 0xd646a6c19804c, 0x3081740aa04d, 0x3e81840ba04d, 0x35e9a9b070837c0ac04e, 0x6a6f47e0ff07883bc0ca04e, 0xe703781a00cf065031811c04e, 0x39c0f1067830c15e04e, 0xe703b81bc0d0067832818c04e, 0x1ac8d4d87381dc0de068032818c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x30817c0ae04f, 0x5c01e008003881a00ce04f, 0x3f81c40de04f, 0x77837c19e04f, 0x97019e04f, 0xa8419e04f, 0x5c01e007f03881b00d0050, 0x35e80e106c83240ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x3e81840ba055, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x3c81dc0ce057, 0x1ae057, 0x6bd358e17806b035010007d03c81a00ce058, 0x5e010007903b01d00d0058, 0x1b2059, 0x1f40ea05d, 0x1ba05d, 0x1be05f, 0x4b217003e81c40ca061, 0xa802e007903881b80d0061, 0x4081f40f2061, 0x4081fc0f2061, 0x7002000e106082f8170061, 0x7083641a2061, 0x70837c1b2061, 0x70837c1ba061, 0x9241c2061, 0x9601c2061, 0x9741c2061, 0xd85830c0cc064, 0x36160c303e01c40de064, 0x1d40da065, 0x3e81e40ea065, 0x1dc0de067, 0x1d2069, 0x1f40ea06d, 0x1da06d, 0x1fc0ee06f, 0x4001e20ec064830c152070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01a0070, 0x1b0b07803981c8070, 0x6d9c1e0070, 0xa801e2071, 0x1ea075, 0x1ee077, 0x1f2079, 0xfe07d, 0x1fe07f, 0x4b8221078837019a0c40510248118086, 0x32c0b604f026012e086, 0x92045a0d806803241700b00510280132086, 0x186087, 0x7a03601aa0d0064830c128088, 0x12406601b00b8050026412c088, 0x3900d80680324186088, 0x4460dc05e0274128089, 0x2a4132089, 0x970192089, 0x1a2089, 0x8841b80bc050027412808c, 0x88c1b80bc050027412808c, 0x27412a08d, 0x33413a08d, 0x33c13e08f, 0x186093, 0x3a80fd06c0354186094, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x19406a02d0138095, 0x2f413a095, 0x37413a095, 0xeb03841b00d7069031813e096, 0x7581bc0d806b834818c096, 0x7581ec0d806b834818c096, 0x7581ec0de06b834818c096, 0x8b41ec0f206f035c18c096, 0x5b827c132097, 0x6b827c132097, 0xcdd6634142099, 0x5c82d4152099, 0x6082e4152099, 0x3900d80680324186099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0xcdd663413c09c, 0x13e09d, 0x7e82f416a09d, 0x7083741aa09d, 0x7e83841ba09d, 0x3bc0fe070037c19c09e, 0x7f830417e09f, 0x6f835c19e09f, 0x7f83841be09f, 0xf004001c20de06e03601a00a0, 0xcdd66341c20a1, 0x1860a3, 0x4b20a8, 0x4ba0ac, 0x7e83c41da0ad, 0x6082e416e0b5, 0x7f830417e0b7, 0x7f83dc1ae0b7, 0x36ce0bb, 0x3f41da0bd, 0x3fc1be0bf, 0x18a0c3, 0x18e0c3, 0x54025c0e403c41920c3, 0x1960c3, 0x1a60c3, 0x3a80f406e03601aa0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x35ea0c3, 0x7581ec0de06c035c1a40c6, 0x3841a20c9, 0x7083641ae0c9, 0x3c41a20cd, 0x7083741aa0cd, 0x7e83841ba0cd, 0x7e83c41da0cd, 0x3841a20cf, 0x3c41a20cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7083641ae0d5, 0x7f83841be0d7, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x3fc1ee0ef, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae141, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x440197, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4521cf, 0x4601cf, 0x4381d5, 0x4421d5, 0x4441d5, 0x4501d5, 0x4601d5, 0x43a1d7, 0x4401d7, 0x4441d7, 0x4501d7, 0x4601d7, 0x43a1df, 0x4401e1, 0x4461e1, 0x4521f1, 0x4581f1, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0x3725b67, 0xdb, 0xd4d030008003a, 0x1b0bd646a6f3d21cc07803241860800340140060029, 0xd8583f818607e, 0x1b0b06181e40d2029, 0x1e107e83841a00cf066830c09c04c, 0x1b0b06181e40e2069, 0x6c2c186051, 0x7501b80d806a830c13a099, 0xd85830c0fc07c, 0x3900f106c0324186099, 0x8841f80f806e03601aa0c3, 0xd858404186079, 0x9642000ff07b03c41b00d406181580a8048, 0x9642000f107703601920c3, 0x1b67d4d07002000ff05c0264080036, 0x358c21d07f83c41bc0d8068030c0ac04e, 0x6b1843a0ff07883601a00c3030817c0ac01f, 0x6c2c1c00c304001f40f2061, 0xdeb87c03ac10007883b01b00d7068030c10007f02f00bc04001f, 0x1b6710e83e01b00d006181fc0c205f, 0x6c2c1e00e006182000f2061, 0x6c2c1c00c906182000f2061, 0x6c2c1c00d906182000f2061, 0x6c2c1c00c304001e40c2058, 0x6a6c39c0f106f030c13e04e, 0x6c2f5379ba07c03c41c00de06c035c1aa0c304c82000fe061, 0x33d01980bc035c1aa0c304e02000f207603a01a006a018]
def ts : List Step := [⟨0xd85ea6f4800fd078837c1b00d706a830c13e08003c81840ba018,50,0x5081420138055c02580a6017e029c07580bc018a04a0089812a0240048408f013300d001a407c80f600d400a801400d80192034807300e701d203a8078013501e204e8079010b020403b40760148004000d809b013801b800dc057008a⟩, ⟨0x7c02000fd078837c19e04f,8,0x144037c05280de00f401e003c80fb⟩, ⟨0xdeb888c3e01d60cc04001fa0f106e03601ae0d0061828013a09904a02000fe05e017808003e018,8,0x42007c059001a01c800b800d814f⟩, ⟨0x36160e006182000f2061,65,0x4400e0048c0ad015901f60358089812f025404c80938129024a04a005f014401a200b40ac008a0066022c0ab00ca004000d001b013600fc020809c013900b0018c03f808300c800980aa015302a4054408200aa028a053805700dc01de03c407800f2006e0424081005a01c6040407700ed01d8050c0540148⟩, ⟨0x1b0b06182040f2061,3,0x514047808e⟩, ⟨0x1b0bcdd035c1aa0c304f01f80f2061,46,0x4e8055008c015801d0024004e028c05600fe016a038805380da018803cc098012b021a051c06a00ff015c039c075010a0216040807680ec028602a00a40094028000e004a8145020a036c06880f0020004fc0ad815c⟩, ⟨0x36160f006c03501860a004c81f80f2061,49,0xad023003e8031814b00e804e403f005600fe019002a803f010e0108022809b007a01d804e8043012e0118046003a011a028c05700dc01e203c808080ee0214042c08100ed01d8050c0a400940268050001c009502b6057009f8145⟩, ⟨0x6c2c1fe0f106c035c1a80c303c81d80e8061,29,0x59009c04e4071007e029200f003f806400aa021c079013501e2042c081005a01c6040407700ed01d805200a00038012a056c0ae0085⟩, ⟨0x6c2c1ae0d4061828013a09903f01e40e8061,38,0xa4807f00c8014802b0023018403680988113025804b807980a702be039c075010b020403b40760148028000e00a28085020004fc01380940166037404a80fe02bc03400ad815c⟩, ⟨0x1b0bcdd035c18609e04c81f80f2061,48,0xc8018c0190146029a04700870111004602f4065804a00b204e403f004d011202040b000fe02bc0340059802701e40424081005a01c6040407700ed01d8050c04a00dd012a04fc0a2803401b6056c0ae002d01a203c0042815d⟩, ⟨0x66e82f016008c026010c08003e81e40d006102800a404001f,9,0x32003c02240048052002000940130020⟩, ⟨0x10007e03e01c20d6061828013a099030817c0a801f,13,0x13001b4051c07d00d4019e01d003e8082005e00c004580f2⟩, ⟨0xd85e6e818609e03f01e40ea061,43,0x2bc07a0063017c04e403e808201060190044003202c6022404080a601e402a00a40105027e036c06880b301ba05840b1002d006803c00a28140007002540ad815c0286042c0848106020403b407600ae⟩, ⟨0xfc070835818609d04c81e40c2059,15,0x46c06680f4028e018c06a013900fa020803f808300c8022007900a8⟩, ⟨0x1f80f807083541860b804e8264110018,6,0x878023028e02f806a00cf⟩, ⟨0x1a13cdd08802000ff07083701b00d005c028013a0990440100068018,10,0x2e004b01ca030405e80da004404c008a810f⟩, ⟨0x6c2c44210007883841b80d806182e013a09904a82000fa06102c0100068020,24,0x11600c802f006c00be0194055804b0170030405e80ae01cc02ec06e013501e2042408100ed01d8050c04b00fe⟩, ⟨0x6c2f37410007883841b80d806a030c17009d04c82000fc06102c010006c034,34,0x40003200fc022c09c80da029604c408b0110004605a00b380f2026a03c408080ee0212040807680ec028604fc0a2803401b603c001380940166037404a80fe⟩, ⟨0xd85e6e81b00c304f01f80f2061,51,0x530041010e005e00c001180320184024c045016901fc0578079014801b600ec01f003c02cc0158029816502c2059005980dd004e02500b1002d006805140a00038012a050c0858109020c040807680ec015c03440780105027e056c0ae00a8⟩, ⟨0x6d9c2000ff07883781ac0d006182e013206102f810006c01f,13,0x122022801c40a580fd027201d0041002f0060039c07480f2⟩, ⟨0xd85e6e81ac0d4064030c0f207703081600a8008,21,0xc0026018c04b8139010801f803e80f20210040807680ec0286050001c009502b6057000a001c⟩, ⟨0x6c2f3740c304f01f80f2061,54,0x4b809b0118011c051816b006402000b60091019c02480b50166002200e401e003e00ac014c043816502c80584059802702c4034401680ae020203b808301090214042c08100ed01d8050c0540148012803740a00038012a056c0ae0145020a04fc01a00f0⟩, ⟨0x6bd02f014806b035019008003e81e40ee06803381600a0008,5,0x63027200300430062⟩, ⟨0x12e05200f20650308154092029,2,0x308040⟩, ⟨0x36160d606a03201860b804f81f80f206102f81600aa039,45,0x155024601d408b8082012004e406b806300ae05bc052008c012e05b8043808101e404dc09a80f102100428085810200b4038c08080ee01da03b00a18148012c05000a280d9027e00f800880dd007002540ad815c⟩, ⟨0xd85e6e81ac0d4064030c17007e03c81840b0039,33,0x97001e02680318087027205b003f007d02e000440790108021603740a00038012a056c0190109020403b40760034028600ac01400d202da03c00a2815c⟩, ⟨0x1b0b06b035018607d03c81840b0038,17,0x84012e01f404d008100a40150079010b020403b40760140007002540ad815c⟩, ⟨0xd85e6e81b20c304c81f80f2061,10,0xb8805602e4034006780ce0110056c0ae0145⟩, ⟨0x36179ba06b03501900c303f01e40c2039,6,0x3e807f010605c40790056⟩, ⟨0x35e80d606401e40c2059,5,0x1390104018c0418064⟩, ⟨0x36cfa9a08003fc1c20d806a82e013208802000d8068018,9,0x1120046046005f814b0094016402d00e3⟩, ⟨0x36179ba06b032018609903f01e40c2039,55,0x12405f80c8004402c0089812400de02e807d007300ea020809c817602e800f001f003b00ac039c074813501e204e808080ee029000e006d80d9027e009c04a00b301ba02540ad8173006405d40790109020403b40760034028600ac01400d202da03c00a2815c⟩, ⟨0x1b0bcdd03581900c304c81f80f2061,25,0xb0024018c09c80820108025c04d005200a805dc0ba80f20216040807680ec028602580a00038012a056c0ae0145⟩, ⟨0x6a6b42614006002e816808003e80e8070020,5,0x4c0062012c09e8059⟩, ⟨0x36160f807083601ae0c3050027c13208003f018404001d,47,0x17c014804b002c005400c006a02f203dc0a380c0003a032c0660056004202c0089810c025c04ac06180c901ce03a809a80f1027403c8083810200b4038c08080ee01da03b0082813f01a400ac0a28027012802cc06e8095⟩, ⟨0xd85ea6c39c0de06b034018609f03c81840b8020,18,0x3780ba00e601d40190083010404e407380e9027403c8084810201da03b00a1815c⟩, ⟨0x7381bc0d0067830c13e04e,4,0xde02e807380e9⟩, ⟨0x6c2c18607d03c81840ae038,15,0x25c04d008400a40150085810201da03b00a00038012a056c0ae0083⟩, ⟨0x1b67d4d07002000ff04c81e4072029,4,0x29600f001f0056⟩, ⟨0x1a9a0a0030010007d01d00e004001d,3,0xa4018813d⟩, ⟨0x6c2f3740c304c81f80f2061,39,0x24006600d702fe05f80bd81190244047408d00cd01e805e00bd0173020e040802d010101dc03b407600a8029000e006e80950068036c06c815b02b804fc015802801a405b40780145⟩, ⟨0x6c2c1ac0c304a01f40f206102c0150090038,32,0x15e02d003e0063027202080b900f2012c05f405300fe0148023404d80970134014802a010b0268042808101400070025408080ee01da03b00ad815c⟩, ⟨0x36179ba06181f80f2061,79,0x24007080e00096015c000805801d004700968118018c031c0c080480148001c0468004013601400000097002e000800e801f009a02680538008000c002402900540014004001280260040060001400d901a405b401a001c002802b807380ea01de03c001b8137026a03c408301080214042c081005a01c6040407700ed01d8050c0a400960268050001c009502b6057009f8145⟩, ⟨0x6c2f4820c303c8184092038,21,0x9700a2002c020001200c80420081013b00b4040407700ed01d8050c04b0038012a056c0ae013c⟩, ⟨0x6c2c1ae0c303f01e40c2038,50,0x4b807601460268039014a00aa040c05380f30254048808d00b101ea02d007a00580306039c07480ea027403c8085010b0204052004b0140007002540a28059027004d801b018201b800dc071805a020203b807680ec020004fc0ad815c⟩, ⟨0x36160d706181f80f2061,56,0xc4025c043816f0102003003f005801fe03d404400f30254045004800e101c4013c02f8011007800f802b01840200039c07500f20210042c08101430290025806e8140007002540ad815c027e051409c8059027004d801b018201b800dc071805a020203b807680ec⟩, ⟨0xd85ea6c39c0ff070830c0fa068030815c092008,25,0x6e014801c407e00fa011801cc04b800e001e039c074813a01e404dc09a80f1020203b8084010a020403b40760095⟩, ⟨0x1b0b06181f80f2061,50,0x74013e00b00618091811c023e045c08a809001c2013c02f8011007200f001f005602fa02080c2813900b204e009b00360304051409f80dc006e04e8079005a01c6040407700ed01d8050c0a40096012804d006e8140007002540ad815c⟩, ⟨0x15009702000fd07883241860c105c02a4140040,7,0x17408c80e4023a028007400a5⟩, ⟨0x6c2f4820c906181e40c2039,53,0x6d01b4020c044014101f0021c0350099008201cc04f809800ee023403d80a30310017c02c813a01e40428085810200b4038c0a18148012c025009a00dd028002a408200aa030e03bc08080ee01da03b002b003501b800dc01f0038012a03d00ad815c⟩, ⟨0x36160c906181e40c2039,35,0x34406400bd0160008c089811d016203380100036026c01380258138031202d007a00ae01e004d407880960128015801a80dc006e00ec012803c007002540ad815c⟩, ⟨0x19bacc689203300e106c02e016e0b50500264110018,5,0xd1019002f40580023⟩, ⟨0x36179ba0eb07301b00c806182dc16a09904a81e40c205e,40,0xf6028c04f006600ce00a8016008a006405d406180c80050034405f80bd01cc039c07480ea01e4042408501020286050001c009502b6057008200aa030e03bc08080ee01da03b001a00f0⟩, ⟨0x36179ba0eb07301b00d4064030c16e09f04c81e40c205e,38,0x3d80a3013c0198033802a005802280190175018600a006400d201cc039c07480ea01e4042408501020286050001c009502b6057008200aa030e03bc08080ee01da03b001a00f0⟩, ⟨0xd85e9001b00d006181e40c2039,69,0x6000fc01a809c8040017204f402b80b701a6016c06a80d1031a02f00c6011602a004a808f812602200438087818b01e004e807901370210040802d00e30150052004b0094020802a80c380ef020203b807680ec00ac00d401f018a009600ec027003c026a03c40598020006c04d809c00dc006e02b8012803801ba02540ad815c⟩, ⟨0x36160d606a0320186068030817409a008,13,0x97001e0034031813900fa01f803580f20210040807680ec⟩, ⟨0x1bd7d7a6a6b37425c08003701a80c805e02d414009d04c82500f20610280100074030014808003e008,13,0xa000c00380b9003202d808a805b008004f40318108⟩]
def os : List (Nat × Nat) := [(344,0xd85ea6f4800fd078837c1b00d706a830c13e08003c81840ba018), (345,0x7c02000fd078837c19e04f), (346,0xdeb888c3e01d60cc04001fa0f106e03601ae0d0061828013a09904a02000fe05e017808003e018), (347,0x36160e006182000f2061), (348,0x1b0b06182040f2061), (349,0x1b0bcdd035c1aa0c304f01f80f2061), (350,0x36160f006c03501860a004c81f80f2061), (351,0x6c2c1fe0f106c035c1a80c303c81d80e8061), (352,0x6c2c1ae0d4061828013a09903f01e40e8061), (353,0x1b0bcdd035c18609e04c81f80f2061), (354,0x66e82f016008c026010c08003e81e40d006102800a404001f), (355,0x10007e03e01c20d6061828013a099030817c0a801f), (356,0xd85e6e818609e03f01e40ea061), (357,0xfc070835818609d04c81e40c2059), (358,0x1f80f807083541860b804e8264110018), (359,0x1a13cdd08802000ff07083701b00d005c028013a0990440100068018), (360,0x6c2c44210007883841b80d806182e013a09904a82000fa06102c0100068020), (361,0x6c2f37410007883841b80d806a030c17009d04c82000fc06102c010006c034), (362,0xd85e6e81b00c304f01f80f2061), (363,0x6d9c2000ff07883781ac0d006182e013206102f810006c01f), (364,0xd85e6e81ac0d4064030c0f207703081600a8008), (365,0x6c2f3740c304f01f80f2061), (366,0x6bd02f014806b035019008003e81e40ee06803381600a0008), (367,0x12e05200f20650308154092029), (368,0x36160d606a03201860b804f81f80f206102f81600aa039), (369,0xd85e6e81ac0d4064030c17007e03c81840b0039), (370,0x1b0b06b035018607d03c81840b0038), (371,0xd85e6e81b20c304c81f80f2061), (372,0x36179ba06b03501900c303f01e40c2039), (373,0x35e80d606401e40c2059), (374,0x36cfa9a08003fc1c20d806a82e013208802000d8068018), (375,0x36179ba06b032018609903f01e40c2039), (376,0x1b0bcdd03581900c304c81f80f2061), (377,0x6a6b42614006002e816808003e80e8070020), (378,0x36160f807083601ae0c3050027c13208003f018404001d), (379,0xd85ea6c39c0de06b034018609f03c81840b8020), (380,0x7381bc0d0067830c13e04e), (381,0x6c2c18607d03c81840ae038), (382,0x1b67d4d07002000ff04c81e4072029), (383,0x1a9a0a0030010007d01d00e004001d), (384,0x6c2f3740c304c81f80f2061), (385,0x6c2c1ac0c304a01f40f206102c0150090038), (386,0x36179ba06181f80f2061), (387,0x6c2f4820c303c8184092038), (388,0x6c2c1ae0c303f01e40c2038), (389,0x36160d706181f80f2061), (390,0xd85ea6c39c0ff070830c0fa068030815c092008), (391,0x1b0b06181f80f2061), (392,0x15009702000fd07883241860c105c02a4140040), (393,0x6c2f4820c906181e40c2039), (394,0x36160c906181e40c2039), (395,0x19bacc689203300e106c02e016e0b50500264110018), (396,0x36179ba0eb07301b00c806182dc16a09904a81e40c205e), (397,0x36179ba0eb07301b00d4064030c16e09f04c81e40c205e), (398,0xd85e9001b00d006181e40c2039), (399,0x36160d606a0320186068030817409a008), (400,0x1bd7d7a6a6b37425c08003701a80c805e02d414009d04c82500f20610280100074030014808003e008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 344 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x39c1c94e387193891c38e186f430417e0bcc5e12db96c8b3857f2bd95bcac054c2a5150ca7452128493c096046d23091808bc4372038fcc7a237819c8c5061a2f11768b1c5722b214f8a344fe27913509904c225d12688cc46222810788083881c10ab821c05a013 else (if page<2 then 0x631b1758aec5460bb049820c0d5ff2fed7ecbed5f5afa57d0be65ec2ec975ab915c7ae15706b815bfadf56f6afc5762b79558aa7530a9794a4a50521a8113189684ae256d27693749b24c9234915482a4111d88e1468a25112287b436a1ad08c8323f19dfce9273a else 0x8044012006fee7f1bf0df30f8f7c33e15edaf6c7ad3d49e80f267913be1d2ae8f74439b5ccae607253915c5ee1b709b849c1ede56e236fdb78d906ba3569aaed4669fb495a48d236903479a32d18686b431a04d01653b28193ac94641b2098fcc7a63ab1c18d6c65)) else (if page<4 then 0x9894c0a5f92f997acbd25e12eb974cb9e59f2c9951c9ea4f327793b49d64e9273937c9b64d726a932498e49724291ac7fe3f91e18dc46962e111587ec3a21c50dc86cc3321890c185d42be1490a084f426e12d08183fc1de07d03d81b40ce065031813c04201f00b else (if page<5 then 0xb825bdedab6b9ac9562eb13587ac35616b09565aa1d50aa53528a90d452a25511a88543ea1d50ca85d42aa13502a8053f69f94faa7c53de9e14eea7653ae9bd4dda6e536e9b54d9a49524692148fa475236911482a3d519689940b9fc4e927233889c0cd6a6b3322 else 0xc30e1830bf85ec2c6133087839c1960bb00d804bffdfcafe17e8beddf66fad7d5be05ee6f6f70b))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 60, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 316) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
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
theorem origin6Pg316 : ∀ k : Fin 1, 5775 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 5825 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (316+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 317) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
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
theorem origin7Pg317 : ∀ k : Fin 3, 5825 ≤ seedRef (317+k.val) ∧ seedRef (317+k.val) < 5898 ∧ seedMask (317+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (317+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 317 ≤ i) (hi : i < 320) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg317 ⟨i-317,by omega⟩
  rw [show 317+(i-317)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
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
theorem origin8Pg320 : ∀ k : Fin 1, 5898 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5952 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (320+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 320 ≤ i) (hi : i < 321) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg320 ⟨i-320,by omega⟩
  rw [show 320+(i-320)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg321 : ∀ k : Fin 3, 6044 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 6094 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (321+k.val)-6044) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 324) : 6044 ≤ seedRef (i) ∧ seedRef (i) < 6094 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6044) := by
  have h := origin11Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6044 ≤ i) (hi : i < 6094) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh11) (i-6044) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 6044+(i-6044)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt11 (i-6044) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg324 : ∀ k : Fin 8, 6094 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 6145 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (324+k.val)-6094) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 332) : 6094 ≤ seedRef (i) ∧ seedRef (i) < 6145 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (seedRef (i)-6094) := by
  have h := origin12Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6094 ≤ i) (hi : i < 6145) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh12) (i-6094) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  simpa only [show 6094+(i-6094)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt12 (i-6094) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg332 : ∀ k : Fin 4, 6145 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 6195 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (332+k.val)-6145) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 336) : 6145 ≤ seedRef (i) ∧ seedRef (i) < 6195 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (seedRef (i)-6145) := by
  have h := origin13Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6145 ≤ i) (hi : i < 6195) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh13) (i-6145) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  simpa only [show 6145+(i-6145)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt13 (i-6145) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg336 : ∀ k : Fin 8, 6195 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 6242 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (336+k.val)-6195) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 344) : 6195 ≤ seedRef (i) ∧ seedRef (i) < 6242 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (seedRef (i)-6195) := by
  have h := origin14Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 6195 ≤ i) (hi : i < 6242) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh14) (i-6195) := by
  simpa only [show 6195+(i-6195)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt14 (i-6195) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6242, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs321 : i < 321
  · by_cases hs317 : i < 317
    · by_cases hs316 : i < 316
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
    · by_cases hs320 : i < 320
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs332 : i < 332
    · by_cases hs324 : i < 324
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
    · by_cases hs336 : i < 336
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh15]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State15]
  by_cases h : i<6242
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6242 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6242) hj
    change Sat f (wantedMask (i-6242))
    rw [q]
    exact outGood f good _ hj
