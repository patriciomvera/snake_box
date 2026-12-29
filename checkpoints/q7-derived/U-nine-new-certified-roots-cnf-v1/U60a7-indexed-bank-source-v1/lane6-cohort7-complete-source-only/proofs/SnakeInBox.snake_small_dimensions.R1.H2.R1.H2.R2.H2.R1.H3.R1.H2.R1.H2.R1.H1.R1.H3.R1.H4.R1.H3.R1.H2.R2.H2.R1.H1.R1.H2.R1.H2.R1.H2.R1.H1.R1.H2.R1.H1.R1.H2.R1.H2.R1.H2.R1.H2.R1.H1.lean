import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x34280ae03380a404e004, 0x66ec2500a803400e005a005, 0x6f5c0a00300100038018008, 0x1bd7cdd66340c204f0180038018008, 0x1bd712c09200a004d014808001c008, 0x19ba08c026010c07902b80e0032008, 0x9402a00700300148098048008, 0x4a015006801c00a4048008, 0x9402a00d003801800a404c008, 0xcdd89202500a803c8194070008, 0x42009, 0x1a4052009, 0x66e8052009, 0x8300b803c010007402800c, 0x6e4c0d603c01800b404800c, 0x97025806c01e00b404800c, 0xb403a00d, 0xcdd00b403c00d, 0x5680f405a00d, 0x13405a00d, 0xd0904b815c06e01f00c004c00e, 0xfc03e00f, 0x13c05e00f, 0x11e00f, 0x41a0b401e00e006c035012008803a014, 0x13409902d007803801b00d4048014, 0x9a02d00e803c01c00d4048014, 0x4d016807301c00d4048014, 0xdb382d010207e01c00d4048014, 0x1a8074032015, 0x1b00b805a82b414609d04c8220068018, 0x2000ff07083601a00c105c026412408a0440180080018, 0x1e40f107503a01c20d805c028013209604401c00c0018, 0xcdd026010c018, 0xcc03601700a004c8258110018, 0x1b506e03601780b804e8264128018, 0x6a68130018, 0x70828c142018, 0x6798142018, 0x492018, 0x46013005801a80a403a019, 0x1a9c06000e8042019, 0xd4d00e8042019, 0x4a015006701a80b4052019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x2080e406a019, 0x4c8164072019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x920132019, 0xcdd021803c01c, 0x198d04f027003c01c, 0xcdd663403c01c, 0xcdd663413801c, 0x679813801c, 0x10404201d, 0x1e80d405a01d, 0x50018004101f00e005a01d, 0x2080f405a01d, 0x2080f406a01d, 0x4900c0030010407a01d, 0x3534248070030007a01d, 0xcdd663413c01e, 0x10404201f, 0x2080fc05e01f, 0x50018008003f810406a01f, 0x3f810407e01f, 0x679813801f, 0xa0030010004101a80b4052020, 0x347c2480a003801800b40400104052020, 0x97428008003c810406a020, 0x1a9cd1f850018008001f00e8070020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x1b0acdd04601c20d90648260070020, 0x50018008002080f8078020, 0x25c124050018008003e8180082020, 0x1a1212405001c00c00560200082020, 0xd4d05001720a904c8218100020, 0x1a9acdd0184074021, 0xd4d0300074021, 0x4c0218082021, 0xcdd0218082021, 0x26412e0300082021, 0xcdd6634082021, 0x6798082021, 0xa2021, 0x142021, 0x30015008602000e8050022, 0x67983500b804c8218050022, 0xcdd8300080022, 0x42207203501980c8022, 0x146023, 0x1a80b4052025, 0x5481a4052025, 0x1b80bc052027, 0x3380bc052027, 0x1dc0ce027, 0x9640d2027, 0x1fc0fc054028c074028, 0x6a01700b0054828c110028, 0x3500e805c02a4146028, 0x67983500e805c0298148028, 0x66ec150028, 0x6798150028, 0x4b2028, 0x1a4062029, 0x2080e406a029, 0xbc02000f207603a01a006a029, 0x3c8104072029, 0x3c81a4072029, 0x1f00a303881a4074029, 0x1e00a303c81a4074029, 0x3c81a40ca029, 0x3c81a40ce029, 0x36cc0a303c81a80d2029, 0x1b0b05181c40d2029, 0xc805181e40d2029, 0x1b0b05181e40d2029, 0x960152029, 0x19ba12c030014602c, 0xcdd096014602c, 0x6a6815802c, 0xd0a679c16202c, 0x4ba02c, 0xcf3050018008002080e005e02d, 0x2080f406a02d, 0xd1f05001800b4040010407002d, 0xd85e7981cc0e402080fc07a02d, 0x3e810407a02d, 0x6d9c2e00f004001a009a02d, 0x5c01e008003881b809a02d, 0xd8583f41e00a303c81a00a002d, 0x3e81c40da02d, 0xa804c8258124033009c02e, 0xd0a679c35c0be055029811c02e, 0x68533ce1ae07702f814602e, 0x6b81dc0be05782a814c02e, 0xd0a679c15c02e, 0x684815c02e, 0x6a6815c02e, 0xa804c8258124033819802e, 0x2080fc06e02f, 0x3f810407e02f, 0x82031, 0x690342624805e82740c0034, 0x1b405c02d41640ad0520274132034, 0xda03f41f20b805a82b4146034, 0x11083f81f20b805a82b4146034, 0xd0986d01fa0f905e02e0146034, 0x1a40d0986d01aa0bc05c02c8148034, 0xd20684c168034, 0xd4d6900168034, 0x4ca034, 0x3c8104072035, 0x3e810407a035, 0x6c2c1fe0f807303900ea035, 0x99016a035, 0xd4d690016c036, 0x16e037, 0x50018008002080f8078038, 0x2f008003c81cc0d0038, 0x5e010007903b01d00d0038, 0x9240b2039, 0x1b66060021808003a, 0xd4d07002000be056827408003a, 0x6c2f47e0e905481c009003a, 0x1a9cd1f832009003a, 0xd85033809c03a, 0x7482e015209904301c40d003a, 0x41807e03e01c80d403a, 0x1a3f07e828c0fc03a, 0x6a6b37603a, 0x6a6b47e03a, 0x9940ea03d, 0x17a03d, 0x684b3741ae05181fc08203f, 0x35341ae05b028c08203f, 0x1fc0de03f, 0x1fc0ee03f, 0x17e03f, 0xd4d030010c040, 0xe004001fa0c105c02b4140040, 0x6a68180040, 0x1b0b05182040c2041, 0x1b9307c02040c2041, 0x1b0b05182040e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x36160e607202040f2041, 0x6c2f47e0e905482180f0048, 0x1c40a2049, 0x2c815c0aa049, 0x3c81640aa049, 0x3c81640ae049, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x1840a204d, 0x6f833c18e04f, 0x5c01e008003881b00d0050, 0x36ce0f004001b80d0050, 0xd7a6b1c1a8054, 0x6c281a8054, 0x3c81840b2055, 0x3c81d40b2055, 0xd7a6b1c1ac056, 0x6c281ac056, 0x600218100058, 0x4081e40d2059, 0x35e9ac706b03500f2059, 0x1b2059, 0x2040fa05d, 0x1b3807203800c8060, 0x36160ff07c83a01b00b805182800e0060, 0x8b42000ff07083601a00a004e0248114060, 0xcf308b42000fd07083601ae0d00500248114060, 0x22d08003841b80d80680248114060, 0x1fe0f907403841b00d005f82e0140060, 0x4500fd07c83a01c20d806802e0140060, 0xf004001c20dc06c0340140060, 0xf003f41c20de06c0340140060, 0xf004001c20de06c0340140060, 0x1b6711684001c20d806a8340146060, 0xd858380146060, 0x26412402c4152060, 0x4c825c05c82d4152060, 0x25c12402e416e060, 0x26412e0920180060, 0x19bacc687802000fd070836019e060, 0x1a9acdd04601820b9054828c0f2061, 0xdebe6e84620e0068028011c061, 0x9601c2061, 0xd85828c0cc064, 0x1b0b07303900cc064, 0x2c40e0064, 0x1d40d2065, 0xdc9ece41cc066, 0x1b0b05181e40e2069, 0x1d2069, 0x1b66cf402180e606a, 0xdc983f81f806b, 0x36ce06b, 0x37ac06b, 0x1da06d, 0x1de06f, 0x6c2c1d20e607202a40f0070, 0x7f83c41d00cd05e02b4146070, 0x12c07c02000f10740334160070, 0x9904b02480f804001fe0f10740340160070, 0x6d9c162070, 0x1b6711603e41e40e806c0340170070, 0x7c02000ff07883a019e070, 0x7c02000f107603a01a0070, 0x6d9c3e010007603a01a0070, 0x7c02000f107703a01a0070, 0x1b0b07803981c8070, 0x542070, 0x66ec1a2071, 0x1b6707e03c80f8072, 0x1ee077, 0x1b0b07c03981c8078, 0x1bd607c03981c8078, 0x1b9307f03f01f0078, 0x1f2079, 0xd85828c0fc07c, 0x1b0b07303900fc07c, 0x1fa07d, 0xd8583f414607e, 0x1fe07f, 0x202081, 0xd4d02e0152086, 0x38c0e606b033818e086, 0x3724086, 0x146087, 0xcc03601700a004c8258128088, 0x12406601b00b8050026412c088, 0x6a01d00b805802a4146088, 0x7201d00d8068032418c088, 0x2a4132089, 0x324132089, 0x22104f027012408a, 0x22d070828412408a, 0x14608b, 0x8a01b80bc050027412808c, 0x2b413a08d, 0x33c13e08f, 0x3dc0fe077839813e08f, 0x146093, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x6d817c0b805b82c814c096, 0x6d81ec0be05b82c814c096, 0x5b827c132097, 0x6b82dc132097, 0x37c13e097, 0x10e83fc1f20d605c02dc146098, 0x492098, 0x6d81fe0b805b828c13e099, 0xdb02f81700b7059029813e099, 0x384142099, 0x1f60db03f81f00be05c02dc146099, 0xd403a016a0b00548298148099, 0x5c82dc152099, 0x6082e416a099, 0x6082e416e099, 0x708364192099, 0xcdd663413c09c, 0x679813c09c, 0x6b01fa0ec05802b414609d, 0x6082f415a09d, 0x70837419a09d, 0x7083741aa09d, 0x37c17e09f, 0xd4d03041460a1, 0x6a681c20a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0x1b0bcdd83841a20a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x6f5b47e0a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x6a01e20c905c02a414c0a4, 0x6d81ec0be05c02dc1640a6, 0x4b20a8, 0x15007c02000fd078832415a0a9, 0x5c82dc16a0a9, 0x7201d00e106c032418c0a9, 0x7c83c41d20a9, 0x4ba0ac, 0x7e83c41da0ad, 0x1620af, 0x7f83c41de0af, 0x4ca0b4, 0x1b670fc03e41e40e8070836016e0b5, 0xfc03f41f20f607083601700b5, 0x7c83dc1ae0b7, 0x7f83e41ee0b7, 0x7e02000f907b03a01b00b8, 0x3fc1be0bf, 0x8083f41e20c1, 0x8083fc1e20c1, 0x3900e806c032418c0c4, 0x1c407203501980c5, 0x3c41a20c9, 0x7c83c41d20c9, 0x3841a20cd, 0xa803e010007e83c41d00cd, 0x7f83841be0cf, 0x3c41c20d1, 0x3ec0fe07c03dc1cc0d6, 0x7f83841be0d7, 0x3f41da0dd, 0x4041fa0dd, 0x1b6708083c81e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x1b6708083e41e40e1, 0xa841de0e9, 0x4041fa0ed, 0xdb383f81f80f2, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae12f, 0x420133, 0x37ae135, 0x418141, 0x37ae141, 0x37ae171, 0x37ae179, 0x438199, 0x444199, 0x45a199, 0x4401a9, 0x4521a9, 0x4581a9, 0x4421ad, 0x4521ad, 0x43a1af, 0x4521af, 0x4421b5, 0x4441b5, 0x4501b5, 0x4581b5, 0x43a1b7, 0x4401b7, 0x4501b7, 0x4581b7, 0x4501c1, 0x4621c1, 0x4421c5, 0x43a1c7, 0x45a1c9, 0x4461e1, 0x45a1e1, 0x4521ef, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x4581f7, 0x4381f9, 0x4401f9, 0x4581f9, 0x9704b0248, 0x4ca249, 0xa804b8258, 0x33cd9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0x2e016e0af051827c13202e, 0x3b, 0x13c09c049022803c01c, 0x1b0b078028c102041, 0xe005181f80f8060, 0x1a9a0a002d41520a3040010405201f, 0x1ac70d403e41700b0054828c132078, 0xd8588b44460f906c0334146060, 0x6b1c4ca1b606002e016e0a304001e40d006002080f4052018, 0x6b1c36c0c005c02dc14608003c8104070019, 0xd63e8fc4b81a906002dc14608003c8180082038, 0x342614007c83001720b705182000c0041, 0x6c2c1d20b8054828c132078, 0x358fa1313203e41d00e105e02e016e0b505182640b2019, 0x358fa1306002dc14608003c018008202c, 0x34260f906c02e016e0ad05182640d006002080f406802d, 0xd0989904900c005b828c13208003c0180082034, 0x347e1f807f83e41a00c005c02dc146080030010405a020]
def ts : List Step := [⟨0xd1f87e01f20e906803001700b705a828c130080030010406802d,38,0xb400ac010e031406780c801a603900dd015f031a063c0af009802ee07100d781b1029e06000a680d801aa05d0072814b02a006c00d700b200ac045c0ac00e9025e027807a01b4⟩, ⟨0x1b67d646a6c2e00e106882000d002d,4,0x190021c0b4816c⟩, ⟨0x347e0f907483001700b705a828c130080030010406802d,33,0xe302dc047c0cd012e013206940d181a4038a071807a0120024a06c40a78180029a036006a811702e803940a58150036006b8059015801d204bc04f01b4⟩, ⟨0x1a3f07c83001700b705a828c130080030010406802d,31,0x14004300b9021e051808901900132068c0d2015d038e05600748056025e05200a4814b02fe05340a800d801aa045c07281b0035c02c804f01b4⟩, ⟨0x1a1306002dc14608003c0180082034,55,0x62c047018e02ea02680d40158011e05dc0a981c2012804480df80f4021c070004300b4010a02e4026804e005202a001381c30390027004f01430288052c0d6814e035e06c40a7815001b0035408b80e5038206f80850149029006c00d700b202fe05340d601b4⟩, ⟨0x347e0ff07c83401800b805b828c10006002080f005a020,8,0x32005180d180b9038801400bf814d⟩, ⟨0xcc684a015006802080d405a021,6,0x31000700e001b002c800a⟩, ⟨0x1a3f07483001700b70518264100078030010406a02d,35,0x6cc047804101280110088806c00da01a00e50050008e072c0e301bf01e805300d8814f035a05380bc817f030005340a800e5021405240a401b0035c02c804181b4⟩, ⟨0x3f81fa0f907403841b00d005f02e01460a003000b805001e,18,0x20812400d80230046806a00d6066c0c5818601c005080a18144029205300d6814e⟩, ⟨0x347e0fe06002e016e0a304001e00d006002080d405a020,40,0x1880338061815701f601b001081cc039a07180d8814f0300036006a8117021405240a40044008e02e405b809400a004440bb815002960094017004d010605fc0a680e5036006b805901b4⟩, ⟨0x1a3f07f03001700b705182000f006002080d405a020,38,0x640088020a05a40b601cd01e807380128094016e02e40170050009a011c0d8814f0300036006a811701ca04280a4814801060110088817702a0052c0d801ae016405fc0a681b4⟩, ⟨0x33761a807402e0146028,2,0x35006c⟩, ⟨0xdb387c01fa0f907403841b00d005c028c0e0060,8,0x1bc05bc0800103024004940ba014b⟩, ⟨0xd1f83f81800b805b828c100078030010406a02d,42,0xdc81cb02b401e404781d10128029403801d0033c061807001cc028e015802d005900b8073c0888177029605300d6814e02f205fc0a6815001b0035408b80e5021405240a401b0035c02c804181b4⟩, ⟨0xd1f83fc1f20e806002e016e0a3040018008203c,28,0xae014008380df0172036c0a3011f032006940d18161024004940bf814d01b0035408b817401ca052c0a801b0035c02c80b001b4⟩, ⟨0xd09830016e0a304001e00c0041,27,0x72802b01c6039803d00e981d2010607240df01c10214052008b81490362053c0bf8180029a054007281b0035c02c80d601b4⟩, ⟨0x1a3f07482f81700b705181e40c005902080d405a021,34,0x9481930258039006980cf018e03180b880ab020a02b80e580f40290050c0a281490296053c0bc814d02a0036002b0117028e01640a600e5036006b805901b4⟩, ⟨0x358e0e806802e016e0a9051828013207903801800b2018,19,0x39006b818702580468010017101fe04140a401490294052c0a7815001b003940d8011c⟩, ⟨0x358e24811684001a00b805b828c14009904401e40c0059,10,0x9600d7023203900c2014f02a0036007281b0⟩, ⟨0xd1f88b017c0b805b828c13208003c81a0070035,18,0x5380a1021204cc0a901a2032605200a18145029206040a681b0035c02c808681b4⟩, ⟨0x68fc17c0b805b828c10007903401800b204101a80b4042018,32,0x1140420066808902e2075c0ec01d60238072c053014b02f206000c0814d02a0027c02d805c00ac045c0a38059029803940d801ae0164009c0ea81b4⟩, ⟨0x68fc1800b805b828c100079030010406a02d,29,0x6c03ac01ec07981d903aa051c05c80560052016402e00a5009a027c041814c035e06c40a7817f029a035408b80e5036006b805901b4⟩, ⟨0x1ac7cdd83401700b7051828013207903481800b2018,6,0x3601d600f603cc07a01b0⟩, ⟨0xd09e6ec1700b705682a014609904001e40d006002c810406802d00f0070030008,39,0x8c09f0097024c025806781b501a406cc053800000ca0198077000900020020039006c024004940a10145029e06b404a81790302053406c00e5036006b805901ac004e02700a701b4⟩, ⟨0x684c1a00c005c02dc1460800300104068021,47,0x3880bb813f026004c40cc819003060608011012b006c007808e01dc02b0020402c009c013c050c0a2814b029c054006c00e503600028021003a03b6015801481af0362053c02c814c00b8075006a8117035c02c80d601b4⟩, ⟨0x34260d006002e016e0a30400180082021,52,0x14a02e40dd81d80326075c0b88105015c047009a015c02a601b80de80e9034c020004081da013e07740ed802700ac00a402d005900b805200a101430292052c0a601ad029c06bc0d8814f02fe05340a800d5022e03940d801ae016406b00ea01b4⟩, ⟨0x68fc4900c005182000f2068030010406a020,22,0x5c0071021c01b8059805101d20698025004d0092027c0d781b1029e05fc0c0814d036006b805901b4⟩, ⟨0x68ff3ce24806002e016e0a304e026410006002080e005a020,22,0xd9808f006c0250022810e010c00fc025004d029806b40a701af0362053c0bf814d036006b805901b4⟩, ⟨0x4901a906c02e016e0a30500270132088,8,0x23204ac0c2011e030e06140900125⟩, ⟨0x1a1306002e016e0a905182641000680300104040018,36,0x10a0780025004d00e401a40f0801e02b0020407300e9013802780ef8027029005240a701af0362053c0bf814d01b0035408b81d4026403940d801ae016406b008e01b4⟩, ⟨0xd0983001700b7054828c1320800340180082020,53,0x11a010002b801c8127020a00f80ed011802a2026c0c20186031804b005a01930324064406980cf015801340de0032006200c001781e2023805200a10143028a05240d6814e035e06c40a7817f029a036006a811703a804c807281b0035c02c80d601b4⟩, ⟨0xd1f83001700b7051827013208002080e006a020,20,0x366023c01b0094008800e4087003e01400134027014c035a05380bf814d036006b805901b4⟩, ⟨0x347e25806c03001700b7051828013809902080e006a020,33,0x19301b805180bb80b0017201300258083010206a00b6010a020c039406100bf017a06d808981e402a006c00bf81ae029a02c80a40120024a05240a581b4⟩, ⟨0x2580d403601800b805b828c14009c04c810406a019,39,0x3d4057801c01b20130042000d02fc00600070062003a00f8008807d00bc011801c81a9035406b00f2802e012a018408b0117035606b40a700a40144069c01a0029035e06c40a781b4⟩, ⟨0xd403601800b805b82a01460a004e026406a019,32,0x1e203bc00d002b000e00ec00e81b002fa05e40168062007001f400601ae0364017402f80bc015207980a4011700c205240a600a2034e00d00a981b4⟩, ⟨0xdb382d015003c01c00d806a02d0148088032014,13,0x6002f803c400c801a003600ac016006201ee05e40be81b2⟩, ⟨0x4001fa0f107403401820b805682800e0040,5,0x19e0328040805d8159⟩, ⟨0x6e4c1fc0fc07c028c0d2029,5,0x78021803d80bb814b⟩, ⟨0x1bd607c028c0d2029,6,0x3c010b01f006c80a40149⟩, ⟨0x6f5f6142580f804001fe0f1074034016007001800b4040008,16,0x400580650090002602b40ad80c90202041007e81ac016406b80d801b4⟩, ⟨0xd8566e82300e106c8324070020,2,0x9c004f⟩, ⟨0x36141f108c04001fe0f807403401920c005182040f2038,35,0x5940b30115027c04f40b5816e01c2037007181ed028206dc06000be029004800928149022c02c405d011700aa06b80d80112032c06740cb819c033006680cf81b4⟩, ⟨0x1bd7d8509602000ff07c03c41d00c906002c014607903800e0060008,26,0xad808e012202e4041004e03dc06280ce01ec00fc050c0a2017802fe059c05881aa035802c805d011700aa06b80d801b4⟩, ⟨0x6c283e214008c04001fe0f807403401920c0054828c0f2038,22,0x2480e8013a00cc0aa8024025e02d8029804e01aa06280f7019c029c02e802a8114022e06b80d801b4⟩, ⟨0x8003fc1f00c005181e40d2029,50,0x2680d6007c00a0012009d026a055401a80a30086024c00a0016012002b40ad80fa020204100f8011400ce054c0f780f400de002c0a7017802f605fc0f5807302ce01d403d00f000ec01d005881ac016402e808b8055035c06c003d81b4⟩, ⟨0xd6307c028012c08003f41f00f107403241520a30380104052024,27,0x2f807381b8013a027801b8083007a003c009807f02b0032407c815402d404080a6014e022c04180b380b10228045c0d701b4⟩, ⟨0xd8508b438c11808003f41f00e806803241800a905182040f2038,27,0x45406e80ea02ac07b40a081b7018202f809001250292053008b00b1035406b005900ba022e01540d701b0022006600cd01b4⟩, ⟨0x8003e01800a905181e40d2029,49,0xd401ba0504019800500900554012012f016c0360029804e01aa07cc0cb818a033e06700f90063022803d00058120024a01d00bc017a02fe07ac039816700ea01e805881aa035802c805d0055035c06c003d81ea03e2045808b81b4⟩, ⟨0x4001f00c005181e40d2029,66,0x95016d025a037407181ed028206dc05f004d016c02d405c803d007804e401c013b033406840c8018a0310067c0ce019d020405640ac007e0350054c0fa011003d407c407a0120024a050c0a2814902980458083017802fe07ac039816700ea01e8078007600e802c40d501ac016402e808b8055035c06c003d81b4⟩, ⟨0x1b38d8505002020fd07883001600a303c819007a029,34,0xc481210276048801c012800a4010002400d0004c009001380d1006603680b9017602e005200a600b1035406b005900ba00aa06b80d800d50226045c05a01b4⟩, ⟨0x1f00c005181e40d2029,48,0x8032c0a980c9002a06e007e003700a401000240027006603680b981ea03ec02d0026804e01aa044c0fa8055017403d00058148029805fc0f5807500e603c003b007401e401dc08b0117029202c40d600b2035c06c003d81b4⟩, ⟨0x2020f805181e40d2029,8,0x3d405900b18116022e01d40fb81b4⟩, ⟨0x37afb0a12c04001fe0f107403801a00b0056828c14007003080f4060008,16,0x2e03b000101a0002407b003f0054016206b806580c901f802d00d801b4⟩, ⟨0x6a682300c1054828c0f2061,5,0xeb0228045c05881b4⟩, ⟨0x1ac612c03fc1e20e8060828c0e000d,14,0x7e013c019200e00098010029801f805881ae02b006a008301b4⟩, ⟨0x37afb0a07f83c41d00c1056828c11e07003080c0018008,19,0x4f009d00fc0246032405680cb0006000800b814c035406b00590054016206b80d801b4⟩, ⟨0x6f5f61410007f83c41d00d006082c01460790380184060008,19,0x3b007681fc03f606800f6015800fc06a00a981fa00a804180bc00b1028006b80d801b4⟩, ⟨0x6f5f61425808003fc1e20e807083241600a305001c00c004001c00c0040008,22,0xb100aa01c6065406e019a0340067c0f601ed024004940bc016700fc02c40d701b002b006a008301b4⟩, ⟨0x12c03fc1f00a303c81a4080029,61,0xcc0116024809e80e30236019006f00dc03340660003019f00c403f804e815c014604d809b801f027004740120027005407f803f007c024004940a7010602f201cc0588140035c06c006d01fd03f007dc078016700f401d403d81eb00e8002c03780f400ec05200790077022c045c0a481b4⟩]
def os : List (Nat × Nat) := [(453,0xd1f87e01f20e906803001700b705a828c130080030010406802d), (454,0x1b67d646a6c2e00e106882000d002d), (455,0x347e0f907483001700b705a828c130080030010406802d), (456,0x1a3f07c83001700b705a828c130080030010406802d), (457,0x1a1306002dc14608003c0180082034), (458,0x347e0ff07c83401800b805b828c10006002080f005a020), (459,0xcc684a015006802080d405a021), (460,0x1a3f07483001700b70518264100078030010406a02d), (461,0x3f81fa0f907403841b00d005f02e01460a003000b805001e), (462,0x347e0fe06002e016e0a304001e00d006002080d405a020), (463,0x1a3f07f03001700b705182000f006002080d405a020), (464,0x33761a807402e0146028), (465,0xdb387c01fa0f907403841b00d005c028c0e0060), (466,0xd1f83f81800b805b828c100078030010406a02d), (467,0xd1f83fc1f20e806002e016e0a3040018008203c), (468,0xd09830016e0a304001e00c0041), (469,0x1a3f07482f81700b705181e40c005902080d405a021), (470,0x358e0e806802e016e0a9051828013207903801800b2018), (471,0x358e24811684001a00b805b828c14009904401e40c0059), (472,0xd1f88b017c0b805b828c13208003c81a0070035), (473,0x68fc17c0b805b828c10007903401800b204101a80b4042018), (474,0x68fc1800b805b828c100079030010406a02d), (475,0x1ac7cdd83401700b7051828013207903481800b2018), (476,0xd09e6ec1700b705682a014609904001e40d006002c810406802d00f0070030008), (477,0x684c1a00c005c02dc1460800300104068021), (478,0x34260d006002e016e0a30400180082021), (479,0x68fc4900c005182000f2068030010406a020), (480,0x68ff3ce24806002e016e0a304e026410006002080e005a020), (481,0x4901a906c02e016e0a30500270132088), (482,0x1a1306002e016e0a905182641000680300104040018), (483,0xd0983001700b7054828c1320800340180082020), (484,0xd1f83001700b7051827013208002080e006a020), (485,0x347e25806c03001700b7051828013809902080e006a020), (486,0x2580d403601800b805b828c14009c04c810406a019), (487,0xd403601800b805b82a01460a004e026406a019), (488,0xdb382d015003c01c00d806a02d0148088032014), (489,0x4001fa0f107403401820b805682800e0040), (490,0x6e4c1fc0fc07c028c0d2029), (491,0x1bd607c028c0d2029), (492,0x6f5f6142580f804001fe0f1074034016007001800b4040008), (493,0xd8566e82300e106c8324070020), (494,0x36141f108c04001fe0f807403401920c005182040f2038), (495,0x1bd7d8509602000ff07c03c41d00c906002c014607903800e0060008), (496,0x6c283e214008c04001fe0f807403401920c0054828c0f2038), (497,0x8003fc1f00c005181e40d2029), (498,0xd6307c028012c08003f41f00f107403241520a30380104052024), (499,0xd8508b438c11808003f41f00e806803241800a905182040f2038), (500,0x8003e01800a905181e40d2029), (501,0x4001f00c005181e40d2029), (502,0x1b38d8505002020fd07883001600a303c819007a029), (503,0x1f00c005181e40d2029), (504,0x2020f805181e40d2029), (505,0x37afb0a12c04001fe0f107403801a00b0056828c14007003080f4060008), (506,0x6a682300c1054828c0f2061), (507,0x1ac612c03fc1e20e8060828c0e000d), (508,0x37afb0a07f83c41d00c1056828c11e07003080c0018008), (509,0x6f5f61410007f83c41d00d006082c01460790380184060008), (510,0x6f5f61425808003fc1e20e807083241600a305001c00c004001c00c0040008), (511,0x12c03fc1f00a303c81a4080029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 453 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x2f01760ba65d22e8172cb865c12da16c4b5e5ab2c79624b0e5792ab94e4a2450f28714049fa4d7269934499e4c725f12c88de46222891187963ad1d60eac75239c1c08da46a63341890c4460e3031728b7c58828614209fc47622610f08584081d40db86d01e8017 else 0x46fa34519e89644122050f8879439a1bd05882a411a06d0007f83f79f2cf8c7c53e01ef0f4a78a3be9df0eb27583969c90df06e336d9af4d786bb3581ab0d546a93539a94d3a69834599b0cd4666330995cca66523279934c9263631798a8c3861730a1830c0a5e5) else (if page<3 then 0x62f315189ec366092fc5794bc85e3af0d780bb55d9ad1968ab3d593ac7d618b0357e2bc15daadd5612b0553ea9453ea9b94c0a525272909482a3e51d28d945ea2e512a7c938e99d4cba64d3249914c7a6313149764aca4d524e92248f241d20c8fa47923991c48e0 else 0x88043ea1eb0d6856c296139094849c2460f5078835c122051017806c025fdafdc7e73e6df2cf927c73e35f14f887c2be11f06f757b5bd49ea0f4f79a3c7de14f0077f3be9dd0ed5769bb19d8aebf75eb97dcb6e426dd36c5b5edad6833411a04cfb675b1b58d6c6a)) else (if page<6 then (if page<5 then 0xa52d22e913481a3ed1ae8d545ea27d13288543da1d50ca85942aa13d0728114019fecf967c73be9de4eee7193779bb4ce26433199894c365fb2fc9764b3e5972c793ac80e3eb1ec8dcc6ca35d1ac8d1467e33b1988c8c6422ef15e8aa44ea25b125892448e22d105 else 0xbf8dfb6fa37c8be25ef6f6179dbbd5dcaeb172eb95dcaae5171cb8d5c22e096eab705b5ad996bcb5759f6ccf662b30d92ec4d60cb03d7b6bd15e5ae5d706b715a2acb560aad3565ab0d4e6a0d503a815406a014ffa7f53f29f74faa7cd3d69e94eca73d39a9a54b9) else (if page<7 then 0xe74739b9cbce3e70f3639afcd2e667327989cc0df765e32db96ccb5e5ab2cf966cb2e5932bf952ca86533289941ca064fb275933c9964c725f92ec95e46b2318e0c6b634719f8cdc5de2eb1718b7c5ae2d31678b2c5462971458a0c4be25b129887c42e20f0e185c else 0x1cf7e7b73bf9ddcea))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6522 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6522 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6522 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6522 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6522 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 51, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6522 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 435) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg435 : ∀ k : Fin 1, 7130 ≤ seedRef (435+k.val) ∧ seedRef (435+k.val) < 7175 ∧ seedMask (435+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (435+k.val)-7130) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 435 ≤ i) (hi : i < 436) : 7130 ≤ seedRef (i) ∧ seedRef (i) < 7175 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (i)-7130) := by
  have h := origin14Pg435 ⟨i-435,by omega⟩
  rw [show 435+(i-435)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7130 ≤ i) (hi : i < 7175) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14) (i-7130) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 7130+(i-7130)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt14 (i-7130) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Pg436 : ∀ k : Fin 17, 7350 ≤ seedRef (436+k.val) ∧ seedRef (436+k.val) < 7416 ∧ seedMask (436+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh19) (seedRef (436+k.val)-7350) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Eq (i : Nat) (hl : 436 ≤ i) (hi : i < 453) : 7350 ≤ seedRef (i) ∧ seedRef (i) < 7416 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh19) (seedRef (i)-7350) := by
  have h := origin19Pg436 ⟨i-436,by omega⟩
  rw [show 436+(i-436)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Lift (i : Nat) (hl : 7350 ≤ i) (hi : i < 7416) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh19) (i-7350) := by
  simpa only [show 7350+(i-7350)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt19 (i-7350) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7416, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State19) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs435 : i < 435
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs436 : i < 436
    · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin14Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin19Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin19Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 59 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh20) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 59, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh20]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State20]
  by_cases h : i<7416
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7416 < 59 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7416) hj
    change Sat f (wantedMask (i-7416))
    rw [q]
    exact outGood f good _ hj
