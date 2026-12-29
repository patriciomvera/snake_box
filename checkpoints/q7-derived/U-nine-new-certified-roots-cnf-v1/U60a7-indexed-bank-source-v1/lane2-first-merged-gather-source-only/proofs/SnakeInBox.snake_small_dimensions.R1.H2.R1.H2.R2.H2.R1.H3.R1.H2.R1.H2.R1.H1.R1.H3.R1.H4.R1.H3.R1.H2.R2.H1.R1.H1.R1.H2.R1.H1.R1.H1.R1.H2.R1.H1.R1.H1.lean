import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x37280a302d00e800c004, 0x66e800c004, 0x36c144004, 0x6f5c08802400a0030010005, 0x16005, 0x9402a005, 0x1a80a404a005, 0x1a80b404a005, 0x32812408a005, 0x37240f005101c00ca005, 0x16007, 0xf806402e007, 0x1bd7d9b028413204f0180038018008, 0x8c02600ae0380100064028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x1b0a08c03681ac0d404c01600760380110080032008, 0x19ba12e05002300c004c021810006002080e0032008, 0xa2009, 0x67a014400b, 0x353400b, 0xa200d, 0xa200f, 0x12a015, 0xcdd026010c018, 0x342d98e0618288130018, 0x3c80e4052019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0xcdd663413801c, 0x3e01d, 0xcdd663413c01e, 0x685b31c11806182600f205802b814405201f, 0x50018007f038810407001f, 0x34dda3fcdd05001800ba04302000fe07901d00b4052020, 0xa2021, 0x33d19b90540288050022, 0xcf466ec144022, 0xd0b66f4144022, 0x186023, 0x1b6023, 0x3280b4052025, 0x1a40ca025, 0x11883a01a00b805802b41520a0044021c05a028, 0xd403a01700b00548298110028, 0xcf466ec150028, 0x4b2028, 0x6d8194092029, 0x34819c092029, 0x36cc0a303501a4092029, 0x3c81c40d2029, 0x4ba02c, 0x7682b411a02d, 0xa2031, 0xd20684c168034, 0x5e010007903b01a00b0038, 0x34dda3f06002e808003a, 0x1a9ad1f830008003a, 0x1b0a067016809c03a, 0x3725a9ad3683680b403a, 0xd3668fc17403a, 0xd37690417403a, 0x66e810c03b, 0x17603b, 0x372a03b, 0x348144092045, 0x8300e00600288138098048, 0x1a9cd368320184048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x36c0d0049, 0x192049, 0x3595a9b067033009c04c, 0x8003b01c20dc06c034019a0c405002300c004c, 0x1b60d806a834019a0c405182640c004c, 0x3701b00d506803341920c4061826011004c, 0xe603701a00cd065031011804c, 0xe603b01a00cd065031011804c, 0x75039819406e03601aa0d0066830c13004c, 0xe603c41a00cd065031015a04c, 0x7301e20db068033415a04c, 0x15007841e20d0066832418604c, 0x7301fa0f1070833418604c, 0x7301d80dc066832818804c, 0xd646a6c3980ec06e032818804c, 0xd646a6c19804c, 0xd656a7419804c, 0x6b1819804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x1d00de06c034019e0ca064828810e04e, 0x10e83b81b60d0067830814404e, 0x6b2043a0db068031814404e, 0xd646a6c19c04e, 0xd656a7419c04e, 0x6b1819c04e, 0x4fe04e, 0x1840a204f, 0x1c40a204f, 0x77837c19e04f, 0xff06c030c0c0051, 0x1c40c2051, 0x6b2b4da0ce06403080c2051, 0x7f8360186051, 0x1a2051, 0x35edac706b03500ac054, 0x3729a6d06d03500b4054, 0xd7a6b1c1a8054, 0x6b701a8054, 0x1b0a06d03580b4056, 0xd7a6b741ac056, 0x3f81e40ee057, 0x1b2059, 0xd856b741b405a, 0x6bdc1b405a, 0x28810c05b, 0x1b605b, 0xdca03c01d40e0038019c0c8060, 0x1b92070019c0c8060, 0xe4070036c0c8060, 0x6e501e00ea07001c00ca060, 0x6e481c80e003901a80cc060, 0x6d981d40e607203800d4060, 0x2310f004001fa0e106d03601ae0d005d0248114060, 0x7801b60d8068028c132060, 0x7603941c20db06a8334132060, 0xd916c2c3c00db06c0340132060, 0x4001f20f407403841b80d806802e0140060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf003f41c20de06c0340140060, 0x7801f20e106d8340140060, 0xf004001c20de06e0340140060, 0x11004001c20dc06c0324186060, 0xdb36bd41c0060, 0xd916c2c1c0060, 0x6cd81c0060, 0x9601c2061, 0x9741c2061, 0x6e501e007203801a80cc064, 0xf806d81e00cc064, 0x1b95d85830c0cc064, 0x6e481e40ea07303900cc064, 0x1b92078036c0e0064, 0xd7a83901b6064, 0x6cd81c8064, 0xd9b69b41ce064, 0xce065, 0xd6065, 0xe6065, 0x1ca065, 0x1b66d9b83940d4066, 0x36cdb3707503980d4066, 0x1b6407503980d4066, 0x37ac0fe07e03c00e0066, 0x1b9207303901b6066, 0xd6067, 0x1ce067, 0x1d2069, 0x1b6407503981c806a, 0xdb26cdc1d406a, 0x6d8c1fc0fc07903c00e006b, 0xdc983f81f806b, 0x10007883b01d00e106d8360140070, 0xf804001e20ec0740340160070, 0x1b6512c036c162070, 0xdca03c0186070, 0x7c02000f10770334192070, 0x25808003c41d00e106d836019a070, 0x7c02000f107703a01a0070, 0xdb283c01b6070, 0x36ca0fe07e03c81e0070, 0x6d9c1e0070, 0x542070, 0x4081fc0f2071, 0x36ca0fe07a835416a078, 0x36ca0fe07e03e01e4078, 0x1b9307f03f01f0078, 0x1f2079, 0xde06e4c1f807c, 0xfe07d, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x202081, 0x22107e83b41c20d806a8288114086, 0x66e8176086, 0x66e81b6086, 0xe403e41ce0d80680324110087, 0x264112087, 0x33c11e087, 0x3520f207883a81b00d50648308144087, 0x146087, 0x7382a414e087, 0x186087, 0x67832418e087, 0x73832418e087, 0x3900f10738360192087, 0x13f07381e20e7068033c194087, 0x8c41a00b00500238118088, 0x4001d00e106f03601aa0d00668324140088, 0xd403a01700b00548298148088, 0x3900d80680324186088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x11a089, 0x324132089, 0x324152089, 0x748364192089, 0x970192089, 0x18608b, 0x8841b80bc050027412808c, 0x33413a08d, 0x33415a08d, 0x76833418a08d, 0x9f839c0db068033c18c08e, 0x37c13e08f, 0x77833c18e08f, 0x186093, 0x3a80fd06c0354186094, 0x7501b80d806a8348188094, 0x11083901b60d806a8330190094, 0x7501e80dc06c03541a4094, 0x6a82d4132095, 0x492098, 0x384142099, 0x3500f907882a4146099, 0x7c82e4152099, 0x3900f9078832418c099, 0x6c8354192099, 0x7501f20e506d835419a099, 0x7c83641aa099, 0x7801f20f1070836c1b0099, 0x7e82f416a09d, 0x70837419a09d, 0x7e83841ba09d, 0x3bc0fe06f835819c09e, 0x70837c1ae09f, 0xcdd66341c20a1, 0x8841e40ea07303901840a2, 0x8881e40ea07303901840a2, 0x8a41e40ea07303901840a2, 0x1860a3, 0x1ca0a3, 0x1ce0a3, 0x35ea0a3, 0x6e536160a3, 0x37240a3, 0x1a407202d01580a5, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x9601620a9, 0x3d80fc07683901980ac, 0x4ba0ac, 0x7883b419a0ad, 0x15007c02000f107703a01c20b0, 0xa801e20b1, 0x7c83d41aa0b5, 0x7e02000f907b03a01b00b5, 0x8741fc0fc07903a81b40ba, 0x8841fc0fc07903a81b40ba, 0x1b60bb, 0x1fa0bb, 0x372a0bb, 0xdca84041c20c1, 0x18a0c3, 0x18e0c3, 0x7501e80e106e03541920c3, 0x1960c3, 0x1b60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x34d80c3, 0x35ea0c3, 0x6e536160c3, 0x3900e806c032418c0c4, 0xe683a01b60d806a83401920c4, 0x3980ec06d834019a0c4, 0x7501e80dc06c03541a40c4, 0x8841f00e406d83601aa0c4, 0x6a83341920c5, 0x7283541920c5, 0x72835419a0c5, 0x3b41ca0c5, 0x7083641aa0c9, 0x3a80f9072836c1aa0c9, 0x7083641ae0c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x7883a41ce0c9, 0x7c83a41ce0c9, 0x7c83c41d20c9, 0x1b60cb, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0x7e83c41da0cd, 0x7883bc1ce0cf, 0x1b60d3, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x1ba0db, 0x1be0db, 0xd7a83981c80db, 0x1d60db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x33700db, 0x33cc0db, 0x34de0db, 0x35340db, 0x6e4b6160db, 0x6f5b6ca0db, 0x36ce0db, 0x372a0db, 0x8083e41e20e1, 0x8083f41e20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x6d881d40e4, 0x3d41da0e5, 0x3dc1de0e7, 0x36cdb0b07c83c41d40e9, 0x4041fa0ed, 0x5420f0, 0x4041fa0f5, 0x6e541fc0fc, 0x41a119, 0x42a119, 0x37ae119, 0x37ae129, 0x37ae141, 0x428179, 0x442195, 0x4381a5, 0x4421a5, 0x4381a9, 0x4521a9, 0x4621a9, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4461cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x4461cf, 0x4521cf, 0x4601cf, 0x4381d5, 0x4421d5, 0x4441d5, 0x4501d5, 0x43a1df, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4401e9, 0x4581e9, 0x4421ed, 0x4521f1, 0x4581f1, 0x4581f9, 0x9704b0248, 0xa804b8258, 0x54227f, 0x337598f, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x37ada41, 0x34dda43, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x35edacb, 0x6f5b5ebadd, 0x6e53647add, 0x3615af5, 0x3645af7, 0x366db0b, 0x36c9b0b, 0x3781b95, 0x37adbc1, 0x1b9407f830c0f2051, 0x34dd9bccc7030c0aa03a00c805c02a00a, 0x35e80e106c83240ac054, 0x685b37411806182600f205802b81540a2029, 0x10007883b01a00c906182c0152070, 0xcdd046013008603c81600a2035, 0x1f00f107083541a00cd064830c15a060, 0x372a10007083541920c305002200c0051, 0xc304c01e40a2028, 0x2000e106e03601a00c906182e8110060, 0x1a6f06182600f2051, 0x358c0fe07e03841a00cf06182e813804e, 0x1900c304c01e40a204c, 0xd8583fc1c20c906182600f2051, 0x36160c304c01e40aa051, 0x35b80fd06c03401920c304c02500a804c, 0x34dd9ba07e83841a00c906182600a804c01d007802e015, 0x1c809403601920c302880e0052024]
def ts : List Step := [⟨0x1b0b070830c13007902c0144098015,56,0xb601c006c00df01ae05b00af01a6000a03b40778001032e007c00580220040069401c000f03340048012806d0232060408b8185030e05500a981480224044c0bf80f2022c006800c00270304061001f80420216067c07b0029018c06740a801a2034204680d18017⟩, ⟨0xdcaed9f3741c90a003f41c20d806b834018609403f81800a8038,28,0x4600ec0588021031004300a300f100e0020004380df02e405b00af816102bc035806f01110232060c0c081170084042c0790116⟩, ⟨0xd85838418609803c8144098015,44,0x56024801a801e01aa069806701a800e6069000e801c00ea069c00b806d0232051c08a015402aa05200890113003400600138182030800fc021010b033e03d801480c6033a054005d81a20342064c08d01a3⟩, ⟨0x1b0b0e4032418607902c8144052019,15,0xac0490035003c03540d300ce00da04680aa01480224044c00d0075⟩, ⟨0x6e54280118080838418609803f81e40c0051,24,0x2200d401d0024021802f000900250306060408b801a0030009c0c10184007e0108085819f01ec00a4063019d⟩, ⟨0x6c2c1c20c304c01e40a204c,51,0x16c0370134025e020004301ab02e4057c0b081aa003a01d4006800e0352068c05d8150034400680790018004e06080c2003f02aa054c08580420326052008d0012004a01b408900d601bc044c014811600ee01e006300f6022206740cf81a1⟩, ⟨0xdcaeb702000e1064830c14007902c8144098019,19,0x13405e80d101140670097015000e201a400e801b00ea01b4063010d01ac03d802d818a⟩, ⟨0xdcaeb734dc0e1064830c1300580288130074038,25,0x150034801b00920071032c005c007800e002400940368014003206000c4018a005000a40c2818701ec054c0ca0193⟩, ⟨0xdcae6e81c20c304c01e40a204c,32,0x17606ac03601ad003a01d40d7015502a606500c981a1003400640c00188031401d80d60078022200a00148185030e067c07b019d008003180790116⟩, ⟨0x372810107f03841a00cd064830c17409803c8164098019,22,0x87814f02dc041c0b2816200a00344027812d00de006c03a810d0220045008a8111023001e006300f6⟩, ⟨0x2020fd07c03841b00d0066832418604c,17,0xfd01a6046c067015e02ee058c0b30057029a05180978112021a04380880113⟩, ⟨0x4041fc0f807083601a00cd064830c17404c,23,0x40807e810100a2034c06a80d1023603380b1017602bc041c08401b10224043408701100226045008a8111⟩, ⟨0xcdd04041c20c304c01e40a204c,47,0x2ac01a0146007202e003a00b902ac02e80ca015202a606600378072024804980d901b0017801b405b81a100b6006800c8180005000a40c28187033e067405f003d008006200c50076035801e006300f6023004440ca81af⟩, ⟨0xbc01fc0f20760388160070029,3,0xe40598034⟩, ⟨0xcdd03841b20c304c01e40a204c,73,0xdc01e0032c03400d901a802240220101015202b0047017c02f405bc07f016602ce05880cc805500ac04c408200ab016406d009780b800e802e40ab00ba032805440a90153033001bc0390124024c01d403680e40096068402d801a003206000140029030a061c0cf819d01e4045801e80400310062803b01ac00f0031807b0118022206540d781b3⟩, ⟨0x2000fd07883841b00d0066832418604c,8,0x1aa023c067008a02bc058c02b012f⟩, ⟨0x4001fc0f107083601a00cd064830c17404c,14,0x8080d500a603380b1015e020e04200db010d0220045008a8111⟩, ⟨0x1ac608003f81f80e106c034019a0c906182e80c004e,8,0x1dc02280d00108022804540888064⟩, ⟨0x66e81c20c304c01e40a204c,28,0xa003440b1819e011404bc0dc006700d402ac0db81b5036606540d780be00da043408801a100b6062803b01ac00f0031807b0111⟩, ⟨0x69bb48210007e83841b00cd064830c0a204c,15,0x1400688163033c022803500ab008400fc0db012f021401b40868110⟩, ⟨0x198e08c030c13007902a814407400a,15,0x658007800e0036004801280280052006800c8185030e067c07b019d⟩, ⟨0x22107e03841b00c304c01e40a204c,37,0x52025a01bc0dd80410210058c0ab816c00da045008a811800b600500c00188031401d80d60078018c04440140185030e067c0a981860308060801381b901ec00a40a8006c⟩, ⟨0x8003841b00c304c01e40a204c,48,0x376010403781b7033603f4047810101a6035408d80ce02ec05780de0150037401b4089010d021c044c08c00b70342016c00a01800310062803b01ac00f003180888028030a061c0cf8153030c06100c10027037203d8014806c⟩, ⟨0x3841b00c304c01e40a204c,49,0x19b01fa023c08080d301aa046c067006f02ec05780dd81bc021601040d881b2037a01b00368112021a04380898118016e068402d8014030006200c50076035801e00630111005006140c3819f02a606180c20182004e06e407b0029⟩, ⟨0x1c20c304c01e40a204c,36,0x32c01c4008000f001c04900930075037c054c0c301840304009c0dc801a0032060000a0188031401d80d60012004a044403c00c6033a00a00c28187033e00a407b01a1⟩, ⟨0x36c07400b,11,0x9800a000801e40a20182030800fc09f8109⟩, ⟨0x1a6d07c836c1aa0c205182640c2051,35,0x3f8073017d02b804040b08053019e0470069012b0240011402c80b00164012002e806a00da04b009d01400312062c07c80eb0148029c07d813c027603dc07c0139⟩, ⟨0xcf406a01f20db05182640a2049,18,0x1780e6006602c002500490274050c05f80c40148029c07d813c027603dc07c0139⟩, ⟨0x8c43e01ec0e406a01f20f1070836c1aa0c905182640a203a,39,0xd8065803501ba04000be80aa015c02a0059003c00bc017002c80cc01fc03a009580e6028a01b409b8079028003e80a2018b01f203ac05200a701f604f009d80f701f004e407280d2⟩, ⟨0x6d83541840a304c81e00a203a,43,0x480027005900bc02bc0e18045038405e40ad816002f005d40b98171010201fc0e080a401d6062405380b6031603ec07c80f801ee01b409e013b0272050c0a00182030800fc09f803e0306060409f0109⟩, ⟨0x8a41f20db06c03541a00c90610288110087,8,0x19e048409400f50180058009d0139⟩, ⟨0xf003e41c80db06c03241840a204c81c40a203a,31,0x5a007a00db0254031c061005f0078020c032806a00ce01b409b8079025804e809c818e031406200a00144017e009c0c10184007e04fc084802a⟩, ⟨0x1f20f006d83541920c205102640a203a,48,0x11001f4006006600c2057404f818b0190030004b80a2031e02940520192014c02c00a481c6024a05cc0b701c5006e005800a801200da04f009d813a0272051001f0183030204f806080bf004e06080c2003f027e042401500e9⟩, ⟨0x3725b640f003c01b60d805102640ca051,12,0x1ca0214046806a014a002404c806d026e04d809c8002⟩, ⟨0x1e007c03c01b60d805102640f0051,15,0x394042807b00d4024404a01c800da04dc09b00b6016a04e809e013b⟩, ⟨0xd8508741b60d0064828809c03a,14,0x638061007801e405f80270304061001f813f021200a80c5818f⟩, ⟨0xf006d83541920c204c81e00a203a,15,0x2500048067039405c00e48141016c071c036813c027600080e200e9⟩, ⟨0x8a41e20db06c03541a00c90610288110087,8,0x19e048409380f50192058009d0139⟩, ⟨0xea03c41ca0db06c03541920a204401e00a203a,22,0x2c005c031607280c7814102ba052805b011c019e04780928121024e01b409e0136026604b009d8140⟩, ⟨0x15006a03480f9074039c1c80b405802b0132087,8,0x19a031407380fe02fa03f008080c1⟩, ⟨0x1cc07883a01c00db06c03241880ad051021c0a204c,18,0x26005f00cc022c0c5805900a601b409b812c028606300c8018e031406200a00144⟩, ⟨0x43a1e006d83601920a204c814409a03a,10,0x4181ca00ba0170036818e031406200a00144⟩, ⟨0x2a011087803a81a8078839c1c80db06a83241880a204c821c0a204c,13,0x1cf039c03b0082811f023c04d809980e9020805640b18129⟩, ⟨0x15007241e20e406d83541920c205102640a203a,40,0x98017c0330083031e062c02c812003a2074009480f302ba057809b812c031806400c7018a031005000a200c3027204e80b70173039803a406080bf004e06080c2003f027e0424015006d⟩, ⟨0x3591a9b0e403a01b00d5064822010e051,8,0xb8018802c80c702400340067806d⟩, ⟨0x7201e20e406d83601aa0c9044021c0f0051,15,0x28405200a0016a02d809581d3031604e0064813c027604e809c8140⟩, ⟨0x6d83541920c204c81e00a203a,30,0x4181ca00d4019c05901d202ba07500e6817302dc07300e580e900da06380c501880280051006080bf004e07100c10184007e04fc084802a⟩, ⟨0x6b2b4da2a10e703c41ce0ca064030810e051,8,0xc60114065004900ce05f8059006d⟩, ⟨0x1a6d0f0036c1b00c806102640a204f,13,0x18b031e0624041804500cc011c036818e031406200a00144⟩, ⟨0x7301e20e506d83541a00cd,3,0x4740910130⟩, ⟨0x6b23537a6d0660320184051,4,0x8c011402c8189⟩, ⟨0xd85e7a01f20f4078836c1b00a204c819c0a2049,21,0xe7010800980a280e500640230025004800da04d809e802a031c06280c40140028805300a18139⟩, ⟨0x7c83c41ca0db06a834019a099,4,0x2c805b40ec00ea⟩, ⟨0x3617a6dcf403e41e20e506d83601aa0c80610288132051,35,0x48c08f00a802d8051407281710118020c02f005d00b4076c02281da026a02700368136026606300c8018e031406200a001440322029c0a0813c027605300a18139⟩, ⟨0x6c2f53a0f1073836c1b00c205102640a204d,15,0x1800b801320106018c02e805c00da06300c8018e031406200a00144⟩, ⟨0x6c2f4da0f907883901b60d8066832018409904381800a204c,32,0x20c052c0e701030208075802a017b02f205a40ad816302b205140ba017302e20230041806d025806300c8018e031406200a001440298051c0a18139⟩, ⟨0x6c2f53ba6d07883901b60d806a83201840a204c821c0f0051,38,0x7100e30168073802a016b02c405680ac0060020804c8059006b00cc01a80ef005a03ba01b409b0133031806400c7018a031005000a2014c016a064809d013c0276051c0a18139⟩, ⟨0x1af5d36e7a01e20db06c03541900c205102640f0051,34,0xb80e102e2000c01601de010600200250046009001140ef809503b802d40c9018d031e0054009006d027804ec09d018e031406200a00144000402fc013802a⟩, ⟨0x37afa40d098a801aa09904a8144088005,11,0x5f40180035000c001c01c000301c6005c00a8012⟩, ⟨0xf8072036c0f0064,9,0xa1014a024404b0139016a04e809e013b⟩, ⟨0x13f03e01e20e406d83601a00cf04c821c0f0060,20,0x2e602140b480e5019401f804f009a013202600f100b5016c04f009b8136025804ec09d0139⟩, ⟨0x36c80f9078836c1b00cd03801940c0049,10,0xa280ad011a00c00528031013204e4051804a⟩, ⟨0x6d904fc0f907883901b60d8068033c19a09904381c00c0049,16,0x19405a40498173014e028407600a500f802580f2013c025804ec09d0139⟩, ⟨0x1f20f107403841b60d806a834019a09904a0238110070,14,0x7000da02d802a0065817502e2051407280ec026c04cc08200b2⟩, ⟨0x1a4007883901b60d806a833c19a0a204c81e00a2049,42,0xae002e02d4031407380ca004c027401880990130023403e01e603c205080f281e300da04b009c813d0286060409f00020182012005180430094019402381040164012406100bf004e06080c2002a⟩, ⟨0xd36e9001e20db06c03541900c205102640f0051,22,0x3d8082016c024409801db0136079c0310047009001140ec818903160780036813c027605000c10184⟩, ⟨0xdc969b41e00db0640308144051,9,0x940012012402281890316063c0a08002⟩, ⟨0x67a01f20f006d828813207203501900a2049,27,0xb4080803502ea039c07f817d0110009801800e5006401e8051809000940124024006d0272051009e80c1017e009c015014e⟩]
def os : List (Nat × Nat) := [(423,0x1b0b070830c13007902c0144098015), (424,0xdcaed9f3741c90a003f41c20d806b834018609403f81800a8038), (425,0xd85838418609803c8144098015), (426,0x1b0b0e4032418607902c8144052019), (427,0x6e54280118080838418609803f81e40c0051), (428,0x6c2c1c20c304c01e40a204c), (429,0xdcaeb702000e1064830c14007902c8144098019), (430,0xdcaeb734dc0e1064830c1300580288130074038), (431,0xdcae6e81c20c304c01e40a204c), (432,0x372810107f03841a00cd064830c17409803c8164098019), (433,0x2020fd07c03841b00d0066832418604c), (434,0x4041fc0f807083601a00cd064830c17404c), (435,0xcdd04041c20c304c01e40a204c), (436,0xbc01fc0f20760388160070029), (437,0xcdd03841b20c304c01e40a204c), (438,0x2000fd07883841b00d0066832418604c), (439,0x4001fc0f107083601a00cd064830c17404c), (440,0x1ac608003f81f80e106c034019a0c906182e80c004e), (441,0x66e81c20c304c01e40a204c), (442,0x69bb48210007e83841b00cd064830c0a204c), (443,0x198e08c030c13007902a814407400a), (444,0x22107e03841b00c304c01e40a204c), (445,0x8003841b00c304c01e40a204c), (446,0x3841b00c304c01e40a204c), (447,0x1c20c304c01e40a204c), (448,0x36c07400b), (449,0x1a6d07c836c1aa0c205182640c2051), (450,0xcf406a01f20db05182640a2049), (451,0x8c43e01ec0e406a01f20f1070836c1aa0c905182640a203a), (452,0x6d83541840a304c81e00a203a), (453,0x8a41f20db06c03541a00c90610288110087), (454,0xf003e41c80db06c03241840a204c81c40a203a), (455,0x1f20f006d83541920c205102640a203a), (456,0x3725b640f003c01b60d805102640ca051), (457,0x1e007c03c01b60d805102640f0051), (458,0xd8508741b60d0064828809c03a), (459,0xf006d83541920c204c81e00a203a), (460,0x8a41e20db06c03541a00c90610288110087), (461,0xea03c41ca0db06c03541920a204401e00a203a), (462,0x15006a03480f9074039c1c80b405802b0132087), (463,0x1cc07883a01c00db06c03241880ad051021c0a204c), (464,0x43a1e006d83601920a204c814409a03a), (465,0x2a011087803a81a8078839c1c80db06a83241880a204c821c0a204c), (466,0x15007241e20e406d83541920c205102640a203a), (467,0x3591a9b0e403a01b00d5064822010e051), (468,0x7201e20e406d83601aa0c9044021c0f0051), (469,0x6d83541920c204c81e00a203a), (470,0x6b2b4da2a10e703c41ce0ca064030810e051), (471,0x1a6d0f0036c1b00c806102640a204f), (472,0x7301e20e506d83541a00cd), (473,0x6b23537a6d0660320184051), (474,0xd85e7a01f20f4078836c1b00a204c819c0a2049), (475,0x7c83c41ca0db06a834019a099), (476,0x3617a6dcf403e41e20e506d83601aa0c80610288132051), (477,0x6c2f53a0f1073836c1b00c205102640a204d), (478,0x6c2f4da0f907883901b60d8066832018409904381800a204c), (479,0x6c2f53ba6d07883901b60d806a83201840a204c821c0f0051), (480,0x1af5d36e7a01e20db06c03541900c205102640f0051), (481,0x37afa40d098a801aa09904a8144088005), (482,0xf8072036c0f0064), (483,0x13f03e01e20e406d83601a00cf04c821c0f0060), (484,0x36c80f9078836c1b00cd03801940c0049), (485,0x6d904fc0f907883901b60d8068033c19a09904381c00c0049), (486,0x1f20f107403841b60d806a834019a09904a0238110070), (487,0x1a4007883901b60d806a833c19a0a204c81e00a2049), (488,0xd36e9001e20db06c03541900c205102640f0051), (489,0xdc969b41e00db0640308144051), (490,0x67a01f20f006d828813207203501900a2049)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 423 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x47da3e91e88dd46c23511528564029e00e786ed36b1b50da669434699e4c946092f696f0b765ac2d595e4abc502277939c9b44ae25511e48f047523991188443ec1c38c805a028313f09483fe1f70f907a43d01d50c9860c28211d06e836413607302400f002c011 else (if page<2 then 0x642b1fd8fcc7b63cb1e18a4c4160c30557dcbd55e52f09764bb05d52e9972cb945c12df96f8b605a52d2168ab445a1ad09676b3a58caba55d0ae55712b855c0adb56d2b655b0ad35672b21578abb5592a7d538a9553d29d14b8a5b52ca9614a8a45502a5a929693c else 0x724b909c5ae1a70a384dc1ee0d704380dc02dfa6e13701b7edbc6dcb6e1b5edae6d6b689b36d8b6b3b581ab2d576a834eda5cd286923489a40d1f68e3461a22d0d6853425a0ad0267bb3d59e0ce166f337597ecbe65eb2d595acac65532a594ec9c64bb259926c8d)) else (if page<5 then (if page<4 then 0x885441a20b0cb85842be15d0a6852c28e12b094849c2320df05a82a413e09503181740aa04d025809402e00cffe7cd3e31f0cf807bfbdc5eb6f4f7a4bcc9e5af237873c21decef5775bb95db4ed6768bb35d78eb87533a75d38e95749ba41d0ae82740b9b9cb6e59 else 0x9754ba65d12e6972cb925c72e2970cb825852c195bca8e53129694aca5252728894049fe4fd27d93e49da4eb27392248ee46722e913c89a449221910487e43d21d90e486e42f21590a484e42520c90448164091f88ea472a38f1c08dfc63231516c8b3c52a277138) else (if page<6 then 0xa9cd476a2d50fa83d3d69e94e6a71d3829bd4dda6e536e9b54d9a69d2fa97b4bca5dd2d29654b1a5752b69594aba5552a69454a0a4fd27a93b455a29d14288b444a19d0a67533689aacd4e6a334099f4cca65f31998b4c3660d305980cbee5f52f1977cbba5db2eb else 0x595ecad655b2a594eca5648b1d58aec4f623b09574eb53594ab8d5c2adf561ab0556aab3558aaad552aa7552aa8d542a9f54eaa35516a85541aa054fea7d53a))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5474 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 21, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5474 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 405) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg405 : ∀ k : Fin 4, 5474 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 5525 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (405+k.val)-5474) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 409) : 5474 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5474) := by
  have h := origin1Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5474 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-5474) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5474+(i-5474)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-5474) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg409 : ∀ k : Fin 1, 5525 ≤ seedRef (409+k.val) ∧ seedRef (409+k.val) < 5571 ∧ seedMask (409+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (409+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 409 ≤ i) (hi : i < 410) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5571 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-5525) := by
  have h := origin2Pg409 ⟨i-409,by omega⟩
  rw [show 409+(i-409)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5571) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-5525) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg410 : ∀ k : Fin 1, 5571 ≤ seedRef (410+k.val) ∧ seedRef (410+k.val) < 5628 ∧ seedMask (410+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (410+k.val)-5571) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 410 ≤ i) (hi : i < 411) : 5571 ≤ seedRef (i) ∧ seedRef (i) < 5628 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5571) := by
  have h := origin3Pg410 ⟨i-410,by omega⟩
  rw [show 410+(i-410)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5571 ≤ i) (hi : i < 5628) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-5571) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5571+(i-5571)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-5571) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg411 : ∀ k : Fin 3, 5628 ≤ seedRef (411+k.val) ∧ seedRef (411+k.val) < 5674 ∧ seedMask (411+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (411+k.val)-5628) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 411 ≤ i) (hi : i < 414) : 5628 ≤ seedRef (i) ∧ seedRef (i) < 5674 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-5628) := by
  have h := origin4Pg411 ⟨i-411,by omega⟩
  rw [show 411+(i-411)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5628 ≤ i) (hi : i < 5674) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-5628) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5628+(i-5628)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-5628) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg414 : ∀ k : Fin 9, 5674 ≤ seedRef (414+k.val) ∧ seedRef (414+k.val) < 5720 ∧ seedMask (414+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (414+k.val)-5674) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 414 ≤ i) (hi : i < 423) : 5674 ≤ seedRef (i) ∧ seedRef (i) < 5720 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5674) := by
  have h := origin5Pg414 ⟨i-414,by omega⟩
  rw [show 414+(i-414)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5674 ≤ i) (hi : i < 5720) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-5674) := by
  simpa only [show 5674+(i-5674)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-5674) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5720, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs410 : i < 410
  · by_cases hs405 : i < 405
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs409 : i < 409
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
  · by_cases hs411 : i < 411
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs414 : i < 414
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 68 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 4, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<68) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<68) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6]
  by_cases h : i<5720
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5720 < 68 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5720) hj
    change Sat f (wantedMask (i-5720))
    rw [q]
    exact outGood f good _ hj
