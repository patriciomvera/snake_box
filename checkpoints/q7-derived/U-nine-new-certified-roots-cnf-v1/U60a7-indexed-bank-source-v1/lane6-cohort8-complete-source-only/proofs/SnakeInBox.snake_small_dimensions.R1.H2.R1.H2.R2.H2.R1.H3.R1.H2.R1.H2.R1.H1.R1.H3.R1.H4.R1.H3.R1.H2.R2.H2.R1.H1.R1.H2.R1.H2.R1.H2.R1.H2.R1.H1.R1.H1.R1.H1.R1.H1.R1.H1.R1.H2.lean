import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x22009002800c004, 0x26412404d00e803c01c00d4032005, 0x68482580ac03600f0052005, 0xdeb821808c02600b0038010007, 0xf806402e007, 0x1b80a404e007, 0x6f5c0a00300100038018008, 0x1bd7cdd66340c204f0180038018008, 0xdebe6e810c0500208038018008, 0xdeb813c09a030010007c018008, 0x8c016007002000c8058028008, 0x6f5f6142580f804001fe0f1074034016007001800b4040008, 0x9402a00700300148098048008, 0x1bd7cdd097410c0800280104070008, 0x1a4052009, 0x337400b, 0x97025806c01e00b404800c, 0xa603300fa065030813408800c, 0x1e00d, 0xcdd00b403c00d, 0x5680f405a00d, 0x13405a00d, 0x11a00d, 0x19ba0a0030010c08002080e005a00f, 0x13c05e00f, 0x11e00f, 0x3374013, 0x9a02d00e803c01c00d4048014, 0x2a8074032015, 0x12a015, 0x2b80dc032017, 0x1a9c0600260080018, 0x33cc22d06c03541a00b80580230110018, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x6a68130018, 0x6798142018, 0x492018, 0xcdd0218042019, 0xcdd6634042019, 0x4a015006701a80b4052019, 0x1c80d4052019, 0x1c80dc052019, 0x68f82500b4054019c05a019, 0x1bd7d4de6e815a0a304681f406a019, 0x3081640aa019, 0x35e9ac706b03500b2019, 0x3535a120a002c4100019, 0x920132019, 0xcdd663403c01c, 0xcdd663413801c, 0x679813801c, 0x2080f405a01d, 0x34241ae0a0030014604101e00dc06a020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0xcdd046013008602c0154070020, 0xb003800c205c02b815409e020, 0xd4d0104074021, 0x1cc0e40700300074021, 0x184082021, 0xcdd0218082021, 0x4c02180c2021, 0x142021, 0x30016808602000e8068022, 0x3301800860260100074022, 0x1900c00430120080022, 0xcdd8300080022, 0x146023, 0x1a80b4052025, 0x9640d2027, 0x4d016807302080d405a029, 0xcf3096028008002080dc05a029, 0xdebe6e813008602c00d4060029, 0x1a4062029, 0x1c80dc06a029, 0xf005181a4092029, 0x1b0b05181a4092029, 0x3881a40ca029, 0x3881a40ce029, 0x1b0b05181c40d2029, 0x1b0b078028c0d2029, 0xcdd096014602c, 0x684815802c, 0x4ba02c, 0xcf3050018008002080e005e02d, 0x2080f406a02d, 0x3e80f406a02d, 0xd1f05001800b4040010407002d, 0x3e810407a02d, 0x68fb37598d0da02e01640a404c810407a02d, 0x7682b411a02d, 0x34241ae077028c11c02e, 0x6b81dc0be05782a814c02e, 0x684815c02e, 0x6a6815c02e, 0x19bb05a0218074034, 0xd4d03f41f20c105c028c080034, 0xda02f01700b50590290128034, 0x36819405e02e016a0b20520270130034, 0xd1f06d01700ad0518274132034, 0x1a3e0da02f01700b20520274132034, 0x1b406a82e016a0b2056829013a034, 0x11083f81f20b805a82b4146034, 0xd4d6900168034, 0x4ca034, 0x7a82d412a035, 0x7a82f416a035, 0x99016a035, 0x68f816c036, 0xd4d690016c036, 0x9640d2039, 0x172039, 0x1b66060021808003a, 0xd4d07002000bc05c028008003a, 0x1a9cd1f830008003a, 0x6e4f376086040818408203a, 0xcdd832009003a, 0x1a9cd1f832009003a, 0xd85033809c03a, 0x6d942020c104301e00e003a, 0x6a6b37603a, 0x6a6b47e03a, 0x3b, 0x17a03d, 0x35341ae05b028c08203f, 0x17e03f, 0xd4d030010c040, 0x2000ec06082f01700ad0518280118040, 0x1b67d4e0284132040, 0xd4d07002000fd05c02b4140040, 0x7001820be05e02e0140040, 0x7001fe0c105e02e0140040, 0xdb387c42000c105c02b4146040, 0x1fe0f906082dc146040, 0x1b67cf307002000f206082e015a040, 0xcf307002000ff06082e015a040, 0x7002000c105f02f0170040, 0x6a68180040, 0x1b0b05182040c2041, 0x18a045, 0x18e047, 0x6a68190048, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x3081740aa04d, 0x1ac8d4d87381dc0de068032811c04e, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0x7881c40d2051, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x1b2059, 0x36160ff07c83a01b00b805182800e0060, 0xff07c83a01c20d706802d4140060, 0x36ce1e008003dc1ea0e106c0340140060, 0x1b6711684001c20d806a8340146060, 0xd858380146060, 0x1b0b07303901c0060, 0xdebe6e84620e0068028011c061, 0x9601c2061, 0x1b0b07303900cc064, 0x1bd6d9b83980cc064, 0x6cd8146064, 0x1d40d2065, 0xe6065, 0x7882040e2069, 0x1d2069, 0x1b6407503981c806a, 0xdc983f81f806b, 0x1da06d, 0x1b6711087c02000fd074027011a070, 0x4001fa0f907883a01b00d506802e015a070, 0x6d9c4c825812407c02000f2074034015a070, 0x12c07c02000f10740334160070, 0x9904b02480f804001fe0f10740340160070, 0x6d9c162070, 0x2000f907a03c41d80e806c0340170070, 0x22c07f83e41e20e806c0340170070, 0x1b6711603e41e40e806c0340170070, 0x9904b02480f804001fe0f107603a0198070, 0x7c02000ff07883a019e070, 0x1ad07c83c81e20ec07503a01a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x542070, 0x7883bc1da071, 0xa801e2071, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x1f2079, 0x1b0b07303900fc07c, 0xde06e4c1f807c, 0xd8583f414607e, 0x6f041fc07e, 0x1fe07f, 0x32c0d604f026012e086, 0x32c0d605b027812e086, 0x353422108083e4182086, 0x3724086, 0x146087, 0xcc03601700a004c8258128088, 0x2000f907a03a01b00b805802a4146088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x11e089, 0x324132089, 0x142089, 0x324152089, 0x970192089, 0x22104f027012408a, 0x23104f027012408a, 0x22d070828412408a, 0x14608b, 0x8b41b80bc050027412808c, 0xd603b01780b005682a814808c, 0x2b413a08d, 0x14208d, 0x3901c407403901b00d4068032415a08d, 0x6b81dc0be05782a814c08e, 0x33c13e08f, 0x33c15e08f, 0x1a208f, 0x146093, 0xda03d01780b805a82c8148094, 0x5a8274132095, 0x28413a095, 0x6a82d413a095, 0x6d81ec0b805b82c814c096, 0x2fc13e097, 0x492098, 0x36c0c105b828c13e099, 0xd4d66e8142099, 0xfc04001fa0f9074036016a099, 0x7201f20e80680324188099, 0x7c8364192099, 0x7c83841b2099, 0xcdd663413c09c, 0x3780fc06002f416809c, 0x13e09d, 0x2f414209d, 0x5e82d415a09d, 0x6082f415a09d, 0x7e837419a09d, 0x7f82fc16e09f, 0x7f830417e09f, 0x11083041460a1, 0xd4d03041460a1, 0xcdd66341c20a1, 0x14a0a3, 0x14e0a3, 0x10007c83d81b00c905c02c01520a3, 0x15004001e20ec06482e01520a3, 0x1560a3, 0xcf3096036a10006082e015a0a3, 0x43a0fe06082f415a0a3, 0x3fc1f20f107603a01b00d005c02dc1600a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1b0b08083e41e20a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0xff07c83541920b505802a414c0a4, 0x4b20a8, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0xa804c825812403381980ae, 0x7f83c41de0af, 0x1820b1, 0x4ca0b4, 0xfc03fc1f20e806a83241700b5, 0xfc04001f20e806c03541700b5, 0x7c83d41aa0b5, 0x7e83e41ea0b5, 0x7f83e41ee0b7, 0xfc04001fe0f907403601ae0b8, 0x8843f010007c83c81de0ed07503a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x9741da0bd, 0x3f41ea0bd, 0x3fc1de0bf, 0x8083e41e20c1, 0x8083f41f20c1, 0x1c407203501980c5, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x7281980cb, 0x7f83841be0cf, 0x7f83c41de0cf, 0x7883bc1da0d1, 0xdeb6c2c1cc0e4, 0x46010107c83c81e20ea, 0x21d07f03f01e40ea, 0x22107f03f01e40ea, 0x22307f03f01e40ea, 0x22c07f03f01e40ea, 0x23007f03f01e40ea, 0x3f41ea0ed, 0x3fc1ee0ef, 0x1b6708083e41e40f1, 0x8083fc1f20f1, 0xdb383f81f80f2, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae135, 0x37ae141, 0x37ae14d, 0x37ae161, 0x442195, 0x43a197, 0x440199, 0x45a199, 0x4441a9, 0x4421ad, 0x43a1af, 0x4521af, 0x4381b5, 0x4421b5, 0x4441b5, 0x4501b5, 0x4581b5, 0x4621b5, 0x43a1b7, 0x4401b7, 0x4421bd, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x45a1c5, 0x45a1c9, 0x4421cb, 0x43a1cf, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4401f9, 0x4501f9, 0x4601f9, 0xa844b8248, 0x4ca249, 0xa804b8258, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0x37adbc1, 0x7c028c0d2029, 0x3f01ac0cc04001f20e806482e01600ad0518274132018, 0x361626412c03e41e20e806803241700a304e02640e0018, 0x3680c805c02b414609d03480d0052018, 0x3580fd07882b414609d, 0x1fc0fc064028c0d2029, 0xa30348104072029, 0x1fc0fc05181c40d2029, 0xa303881a4072029, 0x1a9a12c08841f20e8064828c13e0990380100072029]
def ts : List Step := [⟨0xd4d09601f20e8064828c13e0990380100072029,22,0x4280e902280088035002a009a01c0075815702a8051c0bf010d00e404480b600bc01f6023006900ef⟩, ⟨0xd4d07001f20ea07303901780b805002180e0040,10,0x5580ac025001e8043007401940304046007d⟩, ⟨0x6a684b00f907403241460990380100072029,32,0x52019c0bb0169029003240a7014a02b405640ab818001ec03c40bf8107019603f4082810802120430039011202d802f003d807c023203ec046007d⟩, ⟨0x1a9a07c82b414607002000e4052019,19,0x56809c018001100450038006a00c600a8014810701960420084810b021a01c807d808c⟩, ⟨0x6a683820a303480e4068029,46,0x6f81170262038805b80b801f203c4059006902f001a803580fe02020430086807b004a0408039016d02dc01f00ab814c016205900ac0119024e0138048018100460608089016c017805f4046017b02ea01c4055007d⟩, ⟨0x35341c105181a4072029,30,0xbc80f102f403ac0440070009a060c0a9814a02ac055c086010d00f6023002700900302008c0c1011202d802f00be817b00e205d4055007d⟩, ⟨0x1a9a05181a4072029,25,0x17a011402100c20127009c02400c08023030405b407d816e011801f0055017500e405ec089016c017805f4038807d⟩, ⟨0xdb3897438010007883a01820b805181c0090040,19,0x49809e808b022c049005d80ba025401e00b7016d0112042c0b80172021c021c089007d⟩, ⟨0x6bd358e2210fc07c02000f907903c41d40e807303901920b804301c009e04d,17,0x3b0080025004d00a1013204b009680ef0256048405d80ba025405100990171⟩, ⟨0x1fe0c105181a4072029,59,0x37c09880e201f2045c05800f1016e00940bc006b00540134037807800ee061c04b80b80110041c06580fe02020420084810b021805c004880b1010e04480598172021c05380ab814c02b005a40ad0186021405d40278053021e05c40b7818502d802f0038817d02f601c8055007d⟩, ⟨0xc105181a4072029,31,0x208057011602f2040c09a818801f405280ab0157030c021c0550109021601c80bd811202d802f00be8071021e013c085005302e205bc0c28175⟩, ⟨0x35362580f803e41e20e806803001700a30380100060008,44,0x1e0007c04e003d004e010400380060030024c0300097023002e009e8015022c010c05d80ba0162032c085810c00ac04480b600bc0264041c084010a0166043c0b8816f008a01180b7007502e005c8087007d⟩, ⟨0x1de0ed05181a4072029,45,0x11700d603a802580ef013604600980121021204c80838108021401140b1016802c806280950044009e032c023018902f601c80ba800e009802a808a813d022c014c089016c017805f4038810f02e205bc0c2810b⟩, ⟨0xd8583fc1f20e806002e01460a0038014009e0400180038018008,17,0xf0003e027001e8027000e0018086017002e40438099010702100114023007d⟩, ⟨0x1b0b0d703fc1f20ee07403001700a305001c009e04d02000c0018008,11,0x17800c00190318024c0b7007502e005c8087007d⟩, ⟨0x34241ae077033c14602e,3,0x38402f0060⟩, ⟨0x7e035819808003e41d00c906002e01600ad0518274080018,5,0x176003e05c00b9010e⟩, ⟨0xa804b02210fc06602000f9074033c1980c906002c014608f0270100072029,21,0xea012c01980358029031e035807080e001b2038c039011202d801d40b80172021c05280a7007d⟩, ⟨0x1da0a305001a4072029,58,0x5100a1025e02540c80097031a05c80870132020e042008500b3008a05980af814b02c205200b2816802c804f408b010f021604b80af0162031404a8022004f00e405d4007004c01540054021811500a605c40b781850224032c0c4817b008c01580b600bc02fa01c40c5807d⟩, ⟨0xed05181a4072029,43,0x3980328064008400a401200830322049007e810502d802f0087816d02dc01d40b80172021c05140a70162031404a8022004f019601180c4805302e205bc0c2817d02f601c40390175001c0130055007d⟩, ⟨0x23111086d81f20ec06002c015a0a30508100072029,27,0x3e0083006901ae01bc02100f4005400a406d802401ba032c02300d901c603f4080807202da05b803a817002e404380a5007d⟩, ⟨0x11086d832c0f907883b01d00c906002c015a0a302000e4052019,24,0x18e04b007780f801d0047c082010600d201bc021002a0052032c02300fe020a01c803a817002e40438095007d⟩, ⟨0x5181a4072029,51,0x1b00108122023401ac07780d202ee063c00f8194032606480b4014802a605180a5016402cc05940b08162031404a80220189016604280278053021e05c40b78185022405b005e017d02f601c403900aa00980038065804602e005c80870175⟩, ⟨0x3e41e20ec07403241800b805181c0080018,39,0x1b00108122023401ac07780d202ee063c012001f02da05b803a817002e4043805980730172042c084814802ca05a00b200ba025404480b60111020004280b8816f0102032c05e007d⟩, ⟨0x6f5f3741f80e4071035810007603401920b805a82c015a0a303480d4052019,17,0xdb01bc01b408e01220136012c018016b00dc02a80260107019603f40808175⟩, ⟨0x36cfa9bcdd07203880f907883a01b00c905c02b414608d03901c006a019,11,0x2bc05f80de0058041c0858173021405c40b7812a⟩, ⟨0x1b67d4de8fb3740ec06482e014609803480d4052019,61,0x6f000a0410000013d0002049403f00db0330048804d804b01d4032c02300fd0202003c00d01410018011c0ca800e009802a005380a4005004fc02a0107021004680cb811202d8044408000bc02d005900ae816502b6058805d00b90154042c084812a01660148085005302e205bc0ba8173⟩, ⟨0x7603001700a3034810006a029,74,0x6400cc01e60410090001d01e404f400d812500fc036c0cc012201de03480418199032e029c05400a40050011c08380fd020204200ca807502e005c8087013f028205cc05980730172042c084815502b605880a3016102ba05200b2816802c802e80950054008a04480b601110200042805e01960088013c023005200a605c40b78081019605d4055007d⟩, ⟨0x6b1f47d9ba0fc07203881ac08c03fc1f20f107603a01b00c905c02d41600ad05180e0032008,24,0x3800c800500f5003c036c037802e013403780820120020e03f4080810c021405c409500260196026408d810e⟩, ⟨0x3b01800b805181a4080029,51,0xe8077809b0336026408d8069008406680130196022405b00b4015d02b604440b2016502c4040005d00b901540038084810b032a01d40b80172021c011409f0173021405d405e00b300a401cc0950044009e0118029817102de0204065807d⟩, ⟨0x35e9ac7cdd04601f20d90648218070020,5,0x3a013203bc095809b⟩, ⟨0x1af4d63e6e83901c408c03e41d00e406a03401980c90430160070020,4,0x1dc00e80948099⟩, ⟨0x1fe0f907883a01aa0c906002e016a0a30380100060008,14,0xb2018a02d0044408d811001fa03f804080b300e6032c095007d⟩, ⟨0x7c83c41da0e806483001700b5056828c0e004001c00c0032008,32,0x1400274069802d005c033c0cf01290132067c09e8115022c041c0b8815d02b802d80ce8026027c05cc0b78081008a011808700730196042c095007d⟩, ⟨0x3e41e20ed07403241800b805a828c0e004001c00c0032008,35,0x4e805d813602c604780a480ff019a033808880d502d804480d000fd01fc0424085810a02e202f0059812a033a009809f017300e605bc0408045008c0438065807d⟩, ⟨0xdebe84b3742a00e403601a00c9056028c0fa06c03480d4052019,23,0xc0020013002400000478010000403400240059008e03540b60055022402a800700cb008c003c00d0140⟩, ⟨0x10007f83e41e20e806c03241700b0054828c110070,9,0xbb02c604e80a480ff019c03f407f012a⟩, ⟨0x36cfb0bd1f66e81fe0f907883a01b00cc06482e01680a304401c009a019,26,0x4f80a000220290015801500a804440d18129011c033c09f814302e60428059815d02b802d8085812a018403180840107⟩, ⟨0x7f83001700a30348100052019,56,0x2cc028805800a3022203a804e00d401a4034c06881a4008604540d100c2018c041c084016e00ea05c00b9010a017802b40ae80b6033a009809f0173008a0438039810b0254046802101a103380110027805200a605c40b78081032a05d4007004c0154032c023007d⟩, ⟨0x3001700a30348100052019,34,0x66811101aa05b00890139022c04f40d2819d004c02a8085810e032a011409f01730214014c0ba80bc016601480398044009e05c40b78081019601180ce007d⟩, ⟨0x1b6708003e41e20ed07403601920b8054828c110070,6,0x9e81390346033408580b3⟩, ⟨0x1800b805181a4080029,44,0x4004a402e8115022405b002a0111034e03b80ae015d016c03bc069001f034c06700950044016602f0085004f00a4014c0b6817102dc05bc022807500e60204055010701960118085817002e404380ba807d⟩, ⟨0x1b67d8588b42000d806a8340146060,2,0x4f80a0⟩, ⟨0x1b67d8588b42000d806a83401800a303f010407002d,10,0x1c003e011a06a402d80c2020e04200a10173⟩, ⟨0x36ce25807c83c41da0e806c03241800b8058028c11007002080e0060008,39,0x1c001a8058023e01a8091811b02d0052c0b20161001605b801e007c02de05c40d500c6025204f408a8116019e044802b015c02ba05b005b00bc020e0434095013b021605080b9807d⟩, ⟨0x37ae25807883b41800b805181c40d2029,36,0x298017c0a8006100b8015c075008002da05a801c003902dc003402a003c00f801ec0b78171017a026005480be00a4003806580fd01fc0404082810c032a06a00a1007d⟩, ⟨0xdb389601e20ed06c03241800b805182200d2029,10,0xd580b3035802a8026000e02ea06540d40173⟩, ⟨0x19ba0d603b01600ad051810407a02d,8,0x1b800c806d803400fc03f4080810c⟩, ⟨0xdb3ea6835c1ac07c83d41e20ec07403601a00c005c02c015a0a302080e005a029,19,0x12403500c0023c031409e810400fe00d801b81ae007801ec085810d028205080b9807d⟩, ⟨0x1b67d85e6e81f20e806c03001700a30380104078038,14,0x7e009c014004f404680c4007000dc01f80cb021604300a10173⟩, ⟨0x36cfb0b11683e41d00d806002e014607002080f0070020,17,0xd80138028009e8076018800e001b80d901c6042c06500cb028405cc0d8007d⟩, ⟨0x6d9c3c010007b83d41b00d0060028c082021,7,0x27801f003d0082041c084007d⟩, ⟨0x6d9c4b00f907883b01d00d806483001700a30380104070029,38,0x8e80de00c4036c0d7005800fc06c40d9017102de06bc09181680296044802b016402c205700b0015d02d802d005d00b9016c02cc05e0107019603f40808109025404ec085807d⟩, ⟨0x6d9c4b00f106c03241800b805182200d2029,56,0x1ee04d808200da029e054403800e501240170076002f009400cc00a801601d4009401a007e02da00200b5003800b405b800b800d00a800f003e007b02de05c404c00a9017c01480d981ad028405cc055000e019603f40828109021604300868175032a06a0095007d⟩, ⟨0x6a684b00f106c03401800b805181c40d2029,45,0xed026605a40be015202080170017807001d40094025003800b405a80d60142001a02940530098015202f802880500154003806580fd020a0420084810b021804340ba8195007806a002a007b02da05b803e007d⟩, ⟨0xf907903c41d80ea07403401780ad0550290118070,3,0x36c05c8113⟩, ⟨0x1fc0fc07403601a00cc06482e016a0ad0518274110034,13,0x12900d0033c0a6815c02ba04d009b810701fa0414084810b⟩, ⟨0xd8503e41e20e806c03241700ad05182200e004101e80c005a008,44,0xd004a40a700cf02c405700ae80b8016a04f00db8079001205d004900c3022a04580db00dc00d400c4019001400b0016c01a007e020e03f408081050212042c086010d0194032c095007b007805bc0b8807d⟩, ⟨0x7f83e41e20e807203601980c905e02e016a0b20520274110070,12,0x29c03900b380e70236047409480cf02b8057405a812a⟩]
def os : List (Nat × Nat) := [(383,0xd4d09601f20e8064828c13e0990380100072029), (384,0xd4d07001f20ea07303901780b805002180e0040), (385,0x6a684b00f907403241460990380100072029), (386,0x1a9a07c82b414607002000e4052019), (387,0x6a683820a303480e4068029), (388,0x35341c105181a4072029), (389,0x1a9a05181a4072029), (390,0xdb3897438010007883a01820b805181c0090040), (391,0x6bd358e2210fc07c02000f907903c41d40e807303901920b804301c009e04d), (392,0x1fe0c105181a4072029), (393,0xc105181a4072029), (394,0x35362580f803e41e20e806803001700a30380100060008), (395,0x1de0ed05181a4072029), (396,0xd8583fc1f20e806002e01460a0038014009e0400180038018008), (397,0x1b0b0d703fc1f20ee07403001700a305001c009e04d02000c0018008), (398,0x34241ae077033c14602e), (399,0x7e035819808003e41d00c906002e01600ad0518274080018), (400,0xa804b02210fc06602000f9074033c1980c906002c014608f0270100072029), (401,0x1da0a305001a4072029), (402,0xed05181a4072029), (403,0x23111086d81f20ec06002c015a0a30508100072029), (404,0x11086d832c0f907883b01d00c906002c015a0a302000e4052019), (405,0x5181a4072029), (406,0x3e41e20ec07403241800b805181c0080018), (407,0x6f5f3741f80e4071035810007603401920b805a82c015a0a303480d4052019), (408,0x36cfa9bcdd07203880f907883a01b00c905c02b414608d03901c006a019), (409,0x1b67d4de8fb3740ec06482e014609803480d4052019), (410,0x7603001700a3034810006a029), (411,0x6b1f47d9ba0fc07203881ac08c03fc1f20f107603a01b00c905c02d41600ad05180e0032008), (412,0x3b01800b805181a4080029), (413,0x35e9ac7cdd04601f20d90648218070020), (414,0x1af4d63e6e83901c408c03e41d00e406a03401980c90430160070020), (415,0x1fe0f907883a01aa0c906002e016a0a30380100060008), (416,0x7c83c41da0e806483001700b5056828c0e004001c00c0032008), (417,0x3e41e20ed07403241800b805a828c0e004001c00c0032008), (418,0xdebe84b3742a00e403601a00c9056028c0fa06c03480d4052019), (419,0x10007f83e41e20e806c03241700b0054828c110070), (420,0x36cfb0bd1f66e81fe0f907883a01b00cc06482e01680a304401c009a019), (421,0x7f83001700a30348100052019), (422,0x3001700a30348100052019), (423,0x1b6708003e41e20ed07403601920b8054828c110070), (424,0x1800b805181a4080029), (425,0x1b67d8588b42000d806a8340146060), (426,0x1b67d8588b42000d806a83401800a303f010407002d), (427,0x36ce25807c83c41da0e806c03241800b8058028c11007002080e0060008), (428,0x37ae25807883b41800b805181c40d2029), (429,0xdb389601e20ed06c03241800b805182200d2029), (430,0x19ba0d603b01600ad051810407a02d), (431,0xdb3ea6835c1ac07c83d41e20ec07403601a00c005c02c015a0a302080e005a029), (432,0x1b67d85e6e81f20e806c03001700a30380104078038), (433,0x36cfb0b11683e41d00d806002e014607002080f0070020), (434,0x6d9c3c010007b83d41b00d0060028c082021), (435,0x6d9c4b00f907883b01d00d806483001700a30380104070029), (436,0x6d9c4b00f106c03241800b805182200d2029), (437,0x6a684b00f106c03401800b805181c40d2029), (438,0xf907903c41d80ea07403401780ad0550290118070), (439,0x1fc0fc07403601a00cc06482e016a0ad0518274110034), (440,0xd8503e41e20e806c03241700ad05182200e004101e80c005a008), (441,0x7f83e41e20e807203601980c905e02e016a0b20520274110070)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 383 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x30e9864c2060b2f39750b9a5c92e41714b7654729b94d4a5051e28694209f24b8253923c918488241120089c44c22190b884a41e1e88e586ec3501988c4c6142f21770aac53829b1488a2450226e12008543941a80d005a429c1490a4051423410c07d827c0e4001 else (if page<2 then 0x5622ad9544a9f54f2a254cca5d52e294149ca4d523a9094769dc4eda7353989c44d1268531e98c4c2a60d2f69654a4a4f51e68f2476a34913e867433216d0a6852422a10507a8303f39f68fa47ce3da1eccec275b3ab1cf8e786ec34b99b0ca064e3231904c62629 else 0x82e416a0af038811c08603b014807c00a0030007febfddfe4fe57f03f1df32f8e7bebdddedcf2f7943c6de1cf0c7763b6dd3ae89743ba11ccee316ff3741b74d816923481a38cbf65932c195cbf55ee2f096a8b39598acb965ab28593ac75636b175812bed5e8acb)) else (if page<4 then 0x9f24f8a7c33cc9daced274139d9c3cdfa6fb3759ba4dba6d13639aecd5e69b334995cc9e60f2e3962cb1257529e945ca0e4f5275933c916479236912c88242f210907c82e40d1ff8fe47ee3e71eb8f3473a3991c48ba44061dd0d486942c61610ad854428613905f else (if page<5 then 0xb57da72cf3677b3ad9cace1664b31d986cc165fb2f58dabdd5e3af05702b695b3ad8d6baafb565ab05532a85541a935492a41519a8653e29e74eaa74d3929a94caa5d52de9634a5a5152868c14009ffcffa7fb3fb9fd4fe67f13f79fb4fc67e13ef9f64faa7d13e7 else 0x62bf1598a8c53e28b13f89dc4c6257127877c3b61af0d5869c3461930c5851c27e133089842c2060cb063830c17e0bb05b819bf6df8afbf7d3be85f3af9b7ccbe55f26f7f7b7bdb5ed6f697b3bd95ec6f617a7bd25e7ef29786bc1ddf2eef742b885bc2da16bc))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 53, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 373) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg373 : ∀ k : Fin 10, 6264 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 6320 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (373+k.val)-6264) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 383) : 6264 ≤ seedRef (i) ∧ seedRef (i) < 6320 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6264) := by
  have h := origin1Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6264 ≤ i) (hi : i < 6320) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6264) := by
  simpa only [show 6264+(i-6264)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6264) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6320, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs373 : i < 373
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
theorem osLen : os.length = 59 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 59, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<59) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<59) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State2]
  by_cases h : i<6320
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6320 < 59 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6320) hj
    change Sat f (wantedMask (i-6320))
    rw [q]
    exact outGood f good _ hj
