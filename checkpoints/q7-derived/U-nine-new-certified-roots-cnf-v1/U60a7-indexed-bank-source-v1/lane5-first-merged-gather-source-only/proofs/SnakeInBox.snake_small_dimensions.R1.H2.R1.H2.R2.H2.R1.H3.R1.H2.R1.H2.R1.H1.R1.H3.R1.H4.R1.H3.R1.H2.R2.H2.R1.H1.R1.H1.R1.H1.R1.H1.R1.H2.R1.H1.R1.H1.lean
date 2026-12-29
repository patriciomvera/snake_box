import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x66e800c004, 0x19ba0a0046013008604001a008203801b80d4052004, 0x6f5c49005502680d4010005, 0x8c026006a029010006402c005, 0x1bd7cdd02180a004d018006402e007, 0x19ba08c02600aa038010006402c008, 0x9401a00700300148098048008, 0x4a015006801c00a4048008, 0xcdd0500230098043020008203801b80d404a008, 0x66e8032009, 0x66e8052009, 0xcdd026010c009, 0x33d19ba054028810c009, 0x6f5c4420fd07c83601aa0c301e008003a00c, 0x13403a00d, 0x6f5c0bc03e010007c02c00e, 0x11e00f, 0x1f80dc04e017, 0x6601700a004c82200b2017, 0xcdd026010c018, 0xcc03601700a004c8250110018, 0x23105c02d014009c04c8258110018, 0xcc03601700a004c8258110018, 0x19bacc686601ae0d505c0264110018, 0xcc03541920b805a8280132018, 0x19bacc686601ae0c905c02d4132018, 0x492018, 0xcdd0218042019, 0x4a00f20710148098048019, 0x19ba0a0030010c08003f810406a019, 0x4c8164072019, 0x25c1240380072019, 0x2c8154092019, 0x308164092019, 0x3c8164092019, 0x1c907f83e01e00c303881840a0019, 0x2c815c0aa019, 0x3081640aa019, 0x3c81640aa019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0xb0038010007103081780b8019, 0x5c826412a019, 0x920132019, 0x1a9acdd00e803c01c, 0xcdd021803c01c, 0xcdd663413801c, 0xd4d050018008003e80e004001d, 0x2080f406a01d, 0x28008002080f806a01d, 0x4900c0030010407a01d, 0xcdd663433019406f83601a80b805a026411001d, 0x3535a3f05d027807401e, 0x50018008002080dc05201f, 0x2080fc05e01f, 0x2080fc06e01f, 0xd4d69001740a9053810407e01f, 0xa0030010007d02080d4052020, 0x6d9f37598d0a0030010007202080e005a020, 0x50010004101f00f0070020, 0x50018008002080f0070020, 0xcdd046013008602b8124070020, 0x3535a130a003001740b404001f4070020, 0x1a9acdd0184074021, 0xcdd0218082021, 0xd2066343500e805c02c015a0a204400d0050022, 0x186023, 0x3280d4052025, 0x14a025, 0x34819e705b02b8052027, 0x19e8054028810c028, 0x6a01d00b80548298110028, 0x4b2028, 0x1a9a09403a81cc0e407002a00d406803000e005a029, 0x1b670b803c01cc0e407002000e4068030014005a029, 0x35359ba0a0030010003a01c00dc06a029, 0x4b80c00300104072029, 0x36cc0c303881a4074029, 0x67a01f00f006181a4074029, 0xbc02000f207603a01a0082029, 0xb802a410007d03881940a0029, 0x1c00c303881a40c0029, 0x54829c14a029, 0xe006d03641ac0d504001aa0c306082e015a0a905000e806802c, 0x66eb31a1ac0d5030417e0bc05b82b414802c, 0xd0a679c15802c, 0x5c01e008003881a009a02d, 0x3881b409a02d, 0xd0a679c15c02e, 0x6202f, 0x3881bc09e02f, 0x3f81c40de02f, 0xa800e2031, 0x1b407e83541700b505682a4128034, 0x1a40d0986d01aa0bc05c02c8148034, 0x30c168034, 0xd20684c168034, 0x4ca034, 0x12e0104072035, 0x3e810407a035, 0x3e81e40ea035, 0x7a82f416a035, 0x8841b80d806a830c16a035, 0xd20684c16c036, 0xd4d690016c036, 0x3f810407e037, 0x970492140040010407c038, 0x66e84b814008c03001300860400180082038, 0x1a14cf3e6e82800b10430200082038, 0x25c03c81800b2039, 0x9240b2039, 0x172039, 0xd4d66eb31a1c908003c81d40b805a826408003a, 0xd4d07002000bc05c028008003a, 0x6d9c4b81c0080030c1820b805682a408003a, 0xd4d030008003a, 0xd8507381dc0de065031809c03a, 0xd85033809c03a, 0xdb367a01d408603501980c803a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0x17a03d, 0xa844b8140040016408203e, 0x34819e705b02b808203f, 0x17e03f, 0xd4d030010c040, 0x1b670e003c81ba0c105e02e0140040, 0x7002000c105f02e0140040, 0x4b82480700304172040, 0x26412e09201c0040, 0x15005c00fe071034019c0a0041, 0x4081c40c2041, 0xf006182040c2041, 0x36ce0f204081c80e2041, 0x924182041, 0x960182041, 0x994182041, 0x6a68190048, 0x1c40a2049, 0x3c81640aa049, 0x3081640ae049, 0x3c81640ae049, 0x1c00c303881a40c0049, 0x1b670fc07302000f907883a01b00cd06182e00a204c, 0xdc06c035419a0c9061826011004c, 0x7301aa0d0061827411804c, 0x358c1cc078830c15a04c, 0xf607301ea0f006e034018604c, 0x1cc08083f418604c, 0x6b183980ec06e032818804c, 0x6b1819804c, 0x1c40a204d, 0x3881b40ca04d, 0x7703a01b00c9061823811004e, 0x6b1819c04e, 0x3881bc0ce04f, 0x3f81c40de04f, 0x5c01e007f03881b00d0050, 0x5c01e008003881b00d0050, 0x6d9c1e007d03881b80d0050, 0x5c01e008003881b80d0050, 0x1c40c2051, 0x66030c0e2051, 0x7f8360186051, 0x1a2051, 0x6c281a8054, 0x3c81640ae055, 0x3c81d40b2055, 0x35340c806182600b2055, 0x6c281ac056, 0xc304c01840b2057, 0x3c81dc0b2057, 0x1b2059, 0x1ba05d, 0x8741f00d806181fc0c205f, 0x1be05f, 0x1b3807203800c8060, 0x67a01c00c304481c40d2060, 0x6d981d40e607203800d4060, 0x70030c0e6060, 0x1bd607002e810c060, 0x6f5c1c00c3050027811c060, 0x4c825c05c82d4152060, 0x25c12403e4172060, 0xf806182040e2061, 0xff06182e015e061, 0xdc9ece41cc066, 0x1dc0de067, 0xe006181e40e2069, 0x7882040e2069, 0x18606b, 0x1da06d, 0x1b0ad0a679c35c0aa05301fc0e206f, 0x1de06f, 0xa801e2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x1ea075, 0x1ee077, 0x36cfa3f0fc04001f80e807003601ae0b8051026010c078, 0x1b6708083c8182078, 0x1b9307f03f01f0078, 0x1bd6db283f81f0078, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1f2079, 0x1fa07d, 0x6f041fc07e, 0x202081, 0x22107a03601aa0a204a0248114086, 0x11083d01b80d806a8288114086, 0x32c0b604f026012e086, 0x34c0e605b02b814e086, 0x353422107f03f0174086, 0xdc967a01d4086, 0x186087, 0x19806b83541700b5050026412c088, 0xd403a01700b00548298148088, 0x9603500e805c02a4148088, 0x12e026412a089, 0x2a4132089, 0x970192089, 0x18608b, 0x2b413a08d, 0x33c15e08f, 0x1a208f, 0x186093, 0x10007c83a01b00d506182e016a094, 0x3a80fd06c0354186094, 0x19405a0270130095, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x37413a095, 0x7a835416a095, 0x10007c83d81d00d706a830c170096, 0x7581bc0d806b834818c096, 0x7581ec0d806b834818c096, 0x5b827c132097, 0x6b827c132097, 0x6b82dc132097, 0x25c07002e4132097, 0x2fc13e097, 0x1f40ea06501f00e406c03541a40c406082f415a098, 0x492098, 0x7501b80d806a830c13a099, 0xcdd6634142099, 0x7c82e416a099, 0x7c82e416e099, 0x7c8304172099, 0x25c1240380172099, 0x3900f9078832418c099, 0xcdd663413c09c, 0x13e09d, 0x10007c83d81ae0d506182e016a09d, 0x7e830417a09d, 0x37417a09d, 0x7e83741aa09d, 0x7581b00d7069031817e09f, 0x6f835c19e09f, 0x7f837c1ae09f, 0x7002000c105f02f01700a0, 0x30c1820a1, 0x1860a3, 0x5a82b41520a5, 0x36c1b207b03c817c0ba05c02dc1680a6, 0x5b82bc1520a7, 0x4b20a8, 0x9601620a9, 0x6082e416e0a9, 0x25c07c83801720a9, 0x4421f808003f41f20e806c03541860a9, 0x6a815c0ab, 0x6082fc16e0af, 0x1820b1, 0x6c816c0b3, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0xfc03fc1f20e806a83241700b5, 0x7e83e41ea0b5, 0x7f83e41ee0b7, 0x10007f83e41d00de06c035c1860b8, 0x7e01fe0f907783a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x4420fe07e03c81d40ba, 0x1860bb, 0x7002000f9061830417c0bc, 0x3f41ba0bd, 0x3f41ea0bd, 0x3fc1be0bf, 0x26412e09201c00c0, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x7581fe0f906c035c19e0c3, 0x1a60c3, 0x44210107f03601aa0c3, 0x8741fc0f806f03601ae0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x36c80c3, 0x3900e806c032418c0c4, 0x7581ec0de06c035c1a40c6, 0x7e83741aa0cd, 0x7e83e41ea0d5, 0x7f83e41ee0d7, 0x3f41ea0dd, 0x3fc1ee0df, 0x3f41ea0ed, 0x5420f0, 0x1b6708083e41e40f1, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x41a129, 0x37ae129, 0x418141, 0x37ae141, 0x37ae161, 0x37ae171, 0x37ae179, 0x442195, 0x43a197, 0x438199, 0x440199, 0x444199, 0x450199, 0x462199, 0x43a1a7, 0x4621a9, 0x4421ab, 0x4421ad, 0x43a1af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4461c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4421d5, 0x43a1d7, 0x4421ed, 0x4421f5, 0x4381f9, 0x4401f9, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x37adb67, 0x7303300f806b83541860b805a82640c205902800e805e018, 0x7581fe0d806b830c13e099, 0x66e84421d607f83e01b00d706a830c168099, 0x10e83e01b00d706182d813c098, 0x37ae22808003f41b00c305c018408003a, 0x7002000fd06182e015a040, 0x37adb9307c030c0c2019, 0x8843ac10106c035c1aa0c3, 0x30c0e003a, 0x1b6704081e40e4071, 0x1c007403601860b80408184074029, 0x25c074030c0b003a, 0xf9074030c13206002c8100074019, 0x12e03e41d00c304c818008003a, 0x1e00e806c030c15206f030014008203a01a80a404e018, 0x9701f20e8061830417009903401800a003a, 0x1b6712e05c02800e006002a410007203881a00c00590280104052020, 0x9701f20e806182e015209903401800a003a, 0xf907883a01b00c306002f01700a404c81fc0c004101f80e8058019]
def ts : List Step := [⟨0x4b80f9074030c17009903401800a003a,68,0x2ba03f80b3808b023e008008d80a700d0039801b00e9005a00bc018003f01a403140c3007b008a04fc01e80070094006803e013e009a05a40b58047001804380c28183021404a0099016d026605b80b80079015c05fc0a20146016c031c0208078024205c40b9013401b4021c0c0813101680300098012f025c02d403d017c⟩, ⟨0x12e05001f20c305c826410003a,22,0x26006900c2011c07d80fa01f8044403800da021405b4099807802dc05c003c817102e404d0090807a⟩, ⟨0x12e03e41d00c304c81a00c003a,42,0x9d8095023c024404b016702c6057c0ae815c026c050004580a50148023004c80a6030e06200438181024e04a0098817102e404d00be00ae02fe02d00600130025e04b805a8146016c01e809080da⟩, ⟨0x1b6707c83c01d00d806182e00e2051,22,0x9d8095023c02580b3816302be05740ae01360280022c052808c013202980938128026205c40b90134⟩, ⟨0xdeb88843f010007e83e41ea0e806c030c15209802800e8070030,28,0x100010005012e0184053813d027604680890127025205b40998079028403dc005801b0026036803c012102e205c809a015f⟩, ⟨0x4b81f808003e41d00c906181a00c003a,68,0x10e020c02881180164046405e00a7013a009003a80ab014204f008e80ca018c05000c5816002b6057009b0127021404a0094813102de05b409980d902dc05c003c80b5029002d8068001f002601e0090817102e404d006d005d009204380b4818a018805a805a007a018004c0097812e02f8047808f80ae02fe02e407b8189⟩, ⟨0x25c0fc04001f20e806181a00c003a,36,0x19404e405580a7007c02a8045818c023c04280b7816d026602b80bf80b4018004c0097812e028402d806800b9003e03dc03d001b0026062406d0078024205c40b90134⟩, ⟨0x75836c1b20cb04001f80f907803a01b00d706a830c1700a904c01a00c003a,37,0x10c021a040402c80d601fe016c092810700ec03b8050811c025404e8063014001b404c4099813200f005c003c817102e404d009080b5031402d003d00c0026004bc097017c⟩, ⟨0x12e04001f20e806181a00c003a,76,0x6605e4091000d00ac0414007005801fe00bc04c01040270048c04f80d5018a04e4068818e0156029c01f00aa011604d80ad0158029605880ae815602d005940b38166031a049c070810a025004ac099813202e001e405a8142029002d800f801b0026036803c012102e205c809a010e02d20628062016a017203dc0c480b400f40300098012f025c02b80bf817c⟩, ⟨0x9701f20e806181a00c003a,26,0x3600740196034c0c7801f002603dc0c4813100f005c40b9013401680300098012f025c05080a300b600f4048406d00d0⟩, ⟨0x4b80f9074030c0c003a,58,0x210056006200b801d803d0072022403e00480300006c05f815200de03dc00d013e02bc0444087816902d604d80238049011602cc02900900320049c0850128026604c8021807802dc05c003c817102e404d00be00ae02fe02d00600130025e04b805a8146016c01e809080da⟩, ⟨0x12e03c41d00c306002e01520990300104074019,63,0x34800e81760084042c0c200dd0214010c0a400c7026202f80558028014e0098070016202b605480af006d02d8031004c809402be057009b008b0044049c09400ae00ac00ec00d806e02fe05f40670191016a051805b00da016801e80600130025e04b803c0132026605c003c8171024205c809a017c⟩, ⟨0x6d9f374140060021810007202080d4052019,4,0x18a007401d001b⟩, ⟨0x1b670da06c8330140094035c1aa0c306002e015009904402000e406802080e8070019,27,0x3cc08b00db00be01800c98045000e011c085016d026605b80b8007901f204c8004807b007a006c06d0078024205c40b90134⟩, ⟨0x4b80e806183001700990300104074019,60,0x1d601780a00060014a064c0c2004902d604f80c90194026205100a400be015600a0053802601c005580ab815c02a0057809b008b0044049c09400ae00ac00ec00d806e02fe05f40670191016a05f00a300b601b402d003d00c0026004bc0970078026404cc0b8007902e205c809a0121⟩, ⟨0xdb389703ac1d407003601ae0d506182e4132019,10,0xa0013c01ce03bc078002b01e804a00958131⟩, ⟨0x12e09241d00c304c818008203a,30,0xca8088032c05880ad816102b804d8045802202e205c80938128014e00980558028019c064409a001a01680300098012f025c02b80bf807a⟩, ⟨0x9704920e806182640c003a,48,0x20403fc0a0010502ec0204039007100fe065c0cb017b02b405880b0815e02b6057009b008b014e02ac01100260050006806d0127025004ac09880ae02fe03380c880b400f40300098012f025c03e403c012102e205c809a0132⟩, ⟨0xdb383601aa0c305c02d4140099044010006a018,18,0x40006602b20350033814e029a005007580e101ca0428098807f01b405c40b90134⟩, ⟨0x9701d00c304c818008003a,38,0xae814f026c006404580ab011a02a00538199023001880418127025002b80bf80ce032202d00600130025e04b807c8078024205c40b90134026400b007e807a01be04380b48198⟩, ⟨0xe806a030c17009904401e40c005902080e8052018,55,0x3c01c001000d202dc01680f301e400d00588019002403c009b815002c405280af015b02b8032409b0050011602ac054808d0150029c0938128025601e40570149016c02f80be80b4018004c0097812e016a01e80be00f90264010403c012102e205c809a00da⟩, ⟨0x1b670cc05e02800d506182e013208803c81c80b204101d00d4052018,28,0xd40314034806501e200c802800ff005e02b407500ab002c005000b8079015c02f803d017d02f803e403c012102e205c809a0132⟩, ⟨0xa801f00e806182e01680a904c81800b204101d00e0052018,59,0x2f004200b201a401100bb000601560608051008f0118022c09b016202ba05300a7814d03380184093812802da04cc06c816e02e001e40570144028c05200a480b601b4031c09880be02fa02d4062005d02f8002803c012102e205c809a019b01be033805a007a018004c0097812e⟩, ⟨0x4b80e806182640c003a,62,0x5e00b2017a014405080a500a003180a000c801ce03500b0814d002803ac0ce819b0334037c0870049018805a40b500fd0058066007c80e101ca0428098813200f003640b7017000f205c40b90134015c05200a480b60242036805f017d016a05f003700ce032202d003d00c0026004bc097017f⟩, ⟨0x3801b40d906b035410006a830c1820b805480e806802c,10,0x2a0056026605c003c817102e404d00908109⟩, ⟨0xf006c03541920c304c022010006803000e805a029,22,0xa00138014a024804c004b00ae04c40b9013402f802d00600130025e04b805a8148016c01e809080da⟩, ⟨0x21d0e607003681b20d606a82000f807803601ae0d506183041780b805482600c004101d00e0058029,52,0x144030804c811300a6024c062811400aa0390071006402ee02dc07f803c020a01f8084019f025004ac0990146029002d805f017d019c02d00600130025e04b805a807a02f8006c00980da00f005880aa8056026605c003c817102e404d00908109⟩, ⟨0x97043a1f40ea07303801b40d906b035419408003e01b00d706a830c13006002080e807002c,55,0xc8008802f000600700800001001005dc0348061022002e00d080f6011401b0093812b026405b40a20142028c02d805f017d019c02d00600130025e04b805a807a0016006c00980da00f003100b5017c009204380b480f700ac04cc0b8007902e205c809a0121⟩, ⟨0x25c074030c0c003a,62,0x39808200fe068802b01a002f605680b1016402be055c0ab015402a605280b0815e02b6057009b00e00116029c055810e009203100110026005005a40b5001301ee0678037017d017c03380c880b5016804b806d0127025004bc0980133018001e00b8007902e205c809a012100f405f0057017f⟩, ⟨0x5401c907c03601aa0c305a0260100078034018408203a,38,0x4b809a01d803a003b80c101ce021005000cc01a4052001180cf02f403380938129018003640b7017000f204c0051801300f004840b8817202680368062017c02c205280af815c⟩, ⟨0x8843f010007c83a01b00d706a830c1700a9,9,0xd80274044808f80da024205c40b90134⟩, ⟨0x5401c907403601ae0d506182e015209803c0184074029,44,0x1da069002780d5015e00a807381780160033006901470046033c0bd01a502fc038408500d902dc05c003c813000f4028c0098078024205c40b9013401b403100be016102b405780b3815d02f605880ad815c⟩, ⟨0x25c074030c13003a,53,0xe300b2027004d805c013c030c05100d20290008c02780cf02f402e808881a6026c0380053808b021c012406200ab00520094010816902d402b000980f7024e04a0099807801b205b80b8007902e205c809a012101b404c003d00ae02fe028c0d1817c⟩, ⟨0x25c07403801aa0c305c82640c2059,27,0x4f006c00ef01e0039c0b1016102b6057009b00ab011600ac0138021003403f407a00da024e04a0095812102e205c809a00ae⟩, ⟨0xfc04001fe0f907403601ae0b8,2,0x9d011f⟩, ⟨0x12e07241fe0e806b835418603a,61,0x14600d605e8016001e02e8045c0d48037010a01c806a010301f003a801a80ff02ea05ec09700e101ca04280b7816d01b205b806d0130015c028c0be00f900f004c80b0815f02c805700b1015b02b405400af016702ba050402c80bb0350069c0d1817f00f405c003c817102e404d00908133⟩, ⟨0x9703920ff074035418603a,67,0x1380030173028605180a2804500640370023007d01ae03c408a80ff005e00280430063024c020c075010e009203100308118002c00500b4816a0030038000d008b004e023805581aa00b4016405d80da025e05b4099817000f205f005700f900f004840b88172026804c80d401a7034605fc03d015102b605400a9015e⟩, ⟨0x4420fd06c03541860bd,6,0x6a812302480368070810a⟩, ⟨0x11884001820bc05c02d014009f04e0264110041,6,0xa80f500580420044015a⟩, ⟨0x4b81c9074035418603a,52,0x27204780668029028c006801e8126035a00c4031808500e406b007f802f00c2046006f00ea01d6039c09601200356059c0ad016102ba05780ae0130026204d40b6813300f205f0057004001f201e0090817102e404d009901a8034e068c0bf807a⟩, ⟨0xde0888443a0fe07c03601ae0d506182640de03a,19,0x41807f809c01d4027807380d2025a04800980131026401e0090817102e404d00be0161⟩]
def os : List (Nat × Nat) := [(391,0x4b80f9074030c17009903401800a003a), (392,0x12e05001f20c305c826410003a), (393,0x12e03e41d00c304c81a00c003a), (394,0x1b6707c83c01d00d806182e00e2051), (395,0xdeb88843f010007e83e41ea0e806c030c15209802800e8070030), (396,0x4b81f808003e41d00c906181a00c003a), (397,0x25c0fc04001f20e806181a00c003a), (398,0x75836c1b20cb04001f80f907803a01b00d706a830c1700a904c01a00c003a), (399,0x12e04001f20e806181a00c003a), (400,0x9701f20e806181a00c003a), (401,0x4b80f9074030c0c003a), (402,0x12e03c41d00c306002e01520990300104074019), (403,0x6d9f374140060021810007202080d4052019), (404,0x1b670da06c8330140094035c1aa0c306002e015009904402000e406802080e8070019), (405,0x4b80e806183001700990300104074019), (406,0xdb389703ac1d407003601ae0d506182e4132019), (407,0x12e09241d00c304c818008203a), (408,0x9704920e806182640c003a), (409,0xdb383601aa0c305c02d4140099044010006a018), (410,0x9701d00c304c818008003a), (411,0xe806a030c17009904401e40c005902080e8052018), (412,0x1b670cc05e02800d506182e013208803c81c80b204101d00d4052018), (413,0xa801f00e806182e01680a904c81800b204101d00e0052018), (414,0x4b80e806182640c003a), (415,0x3801b40d906b035410006a830c1820b805480e806802c), (416,0xf006c03541920c304c022010006803000e805a029), (417,0x21d0e607003681b20d606a82000f807803601ae0d506183041780b805482600c004101d00e0058029), (418,0x97043a1f40ea07303801b40d906b035419408003e01b00d706a830c13006002080e807002c), (419,0x25c074030c0c003a), (420,0x5401c907c03601aa0c305a0260100078034018408203a), (421,0x8843f010007c83a01b00d706a830c1700a9), (422,0x5401c907403601ae0d506182e015209803c0184074029), (423,0x25c074030c13003a), (424,0x25c07403801aa0c305c82640c2059), (425,0xfc04001fe0f907403601ae0b8), (426,0x12e07241fe0e806b835418603a), (427,0x9703920ff074035418603a), (428,0x4420fd06c03541860bd), (429,0x11884001820bc05c02d014009f04e0264110041), (430,0x4b81c9074035418603a), (431,0xde0888443a0fe07c03601ae0d506182640de03a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 391 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x3d11e6cf2478d3bc9dcceb47543a89d34e7272d3871c1ce0a6f63781b5cda66d13641aecd646b03579ab8d5a6ac3559a80d3c69c33f19c8cac62530f17b0bca5e32e5170cb7c5ba2c114aca3846d2058f9075e36a1b48d5869a2e81710b6056a22f05d81a804a010 else (if page<2 then 0x716b815c00df06f7b56dab2d586963479a3ad0267f33f19ecced670b371948ca164eb1f58e2c6e62eb171894c3b61c30a984cc2560eafb974ab765b7ad7d6b4add56d2a31504a4a514a8053f49d64e3a70d35898e4b925912b292e48822f512487a4202004fc87da else 0x974cb9e59d2c4930c90e42d2148eac71a3831b18d5c6a23371968c8c60e2af1568a9450a28113989bc456227109879c33a19b0cc865c2aa14d098837c09e041014805c01e00aff67e8bf1df3af5d7aa3d4dea0f4779ebb59da8ed37553a7dd2ee8b740b9e9cc4e60)) else (if page<5 then (if page<4 then 0xb795b8edb56d8b6a5b46d676a4b4fda62cf3675b39d9c2cdf663b315986c8963cb19d8c2c5f62ab0b5852c155faaf8d6c2b29580ab955baa8d544a9dd3fe907477a3a516a8a9448a1ed0de865421a0f507683941ba09501e7ff3fa9f2cf8a7c33e09914c7663330b else 0xd17e8bb4559f0cf6e7733a79a1cace4cb263930c9764b725992bc9564a724f925c91e48b24191ac8ce4131fb8f5c79e3a71b98d3c5e62eb16f8acc53e24f10987fc3f61d70dd85ec1ae067027809bffdfe2fbd7d2bdade3eea973cb9a5cc2e5b715b87dc3ae156fd) else (if page<6 then 0xe89742f9ffcf6e7673a394dc96e3b71b78d5c66e2070cf863c2ee16f0b3857c12e08702f815c03e00efff7fdbf3df0eef7771babdd36e7b739b9adccee33713b72db6ed9f6c1b5bdaaed4f691b41d9fecfb67bb3cd9b6cc7653b14d7deaa754ba68d326957485a34 else 0x7483a3fd1de8e746ba2bd14))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 52, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 372) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg372 : ∀ k : Fin 3, 7234 ≤ seedRef (372+k.val) ∧ seedRef (372+k.val) < 7282 ∧ seedMask (372+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (372+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 372 ≤ i) (hi : i < 375) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg372 ⟨i-372,by omega⟩
  rw [show 372+(i-372)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg375 : ∀ k : Fin 2, 7282 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 7327 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (375+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 377) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg377 : ∀ k : Fin 1, 7327 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 7367 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (377+k.val)-7327) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 378) : 7327 ≤ seedRef (i) ∧ seedRef (i) < 7367 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-7327) := by
  have h := origin3Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7327 ≤ i) (hi : i < 7367) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-7327) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 7327+(i-7327)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-7327) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg378 : ∀ k : Fin 2, 7367 ≤ seedRef (378+k.val) ∧ seedRef (378+k.val) < 7409 ∧ seedMask (378+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (378+k.val)-7367) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 378 ≤ i) (hi : i < 380) : 7367 ≤ seedRef (i) ∧ seedRef (i) < 7409 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-7367) := by
  have h := origin4Pg378 ⟨i-378,by omega⟩
  rw [show 378+(i-378)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7367 ≤ i) (hi : i < 7409) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-7367) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 7367+(i-7367)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-7367) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg380 : ∀ k : Fin 11, 7409 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 7457 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (380+k.val)-7409) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 391) : 7409 ≤ seedRef (i) ∧ seedRef (i) < 7457 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-7409) := by
  have h := origin5Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 7409 ≤ i) (hi : i < 7457) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-7409) := by
  simpa only [show 7409+(i-7409)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-7409) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7457, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs377 : i < 377
  · by_cases hs372 : i < 372
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs375 : i < 375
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
  · by_cases hs378 : i < 378
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs380 : i < 380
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
theorem osLen : os.length = 41 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 41, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State6]
  by_cases h : i<7457
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7457 < 41 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7457) hj
    change Sat f (wantedMask (i-7457))
    rw [q]
    exact outGood f good _ hj
