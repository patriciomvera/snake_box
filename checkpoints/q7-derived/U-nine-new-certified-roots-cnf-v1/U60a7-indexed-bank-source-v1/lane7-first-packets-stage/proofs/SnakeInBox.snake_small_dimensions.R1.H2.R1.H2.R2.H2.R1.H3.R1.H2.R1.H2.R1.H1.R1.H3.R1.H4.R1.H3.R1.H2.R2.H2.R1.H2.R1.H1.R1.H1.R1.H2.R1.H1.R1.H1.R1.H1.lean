import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xb401a006, 0x1a806402a006, 0x13405a01d007803801a80b4032006, 0x6f5c08c02600b0038010007, 0x13c01e007, 0x1b806402e007, 0x4a00f206701a80b4052007, 0x1bd704081fc0ec06803380e006e007, 0x33813c08e007, 0x6f5c0a00300100038018008, 0x6f5c0e204f0178080018008, 0x36140fc07083401520a303e01e00b203701a8080028008, 0x37ae0f005682000e204f01780b4040008, 0x679823009803c8154070008, 0x26010c009, 0x5681b405a00d, 0x34241ac060828c09a00d, 0x13c05e00f, 0x11e00f, 0x1a8074032015, 0x46013005501c0080032016, 0x12e017, 0x26010c018, 0x6798130018, 0x492018, 0x46013005801b80d4040019, 0x6f5c13006702a8124070019, 0xdeb82000f20710338124070019, 0xbc02000f2068033815c070019, 0x308164092019, 0x3c8164092019, 0x2c815c0aa019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0x35e9ac706b03500b2019, 0x21803c01c, 0x679803c01c, 0x2080f405a01d, 0x3e810407a01d, 0x663413c01e, 0x353425c0a003001720a905182000b204101c00a404001f, 0x34241ac060821805801f, 0x2080fc06e01f, 0x6f5c1800b4051810407003701a80b4052020, 0xa0030008203e01b80d405a020, 0x2800f0070030014606002080e005a020, 0xd4d05001800b403f80e005a020, 0x37afa9a060026010c07d01c00dc06a020, 0x34241ae0a0030014604101e00dc06a020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x6a682800a904c8218100020, 0x6798082021, 0xa2021, 0x2180c2021, 0xd4e0300130021, 0x6798130021, 0x6a68180021, 0x4a00e206701c00dc052024, 0x1a80b4052025, 0x5681b405a025, 0x4a014603801a80b4052026, 0x6f5c0ec06e034019c08c026, 0x3380dc052027, 0x3380dc05e027, 0x6a01d00a90530290110028, 0x4b2028, 0x15005c0100071033814005e029, 0x6a682800c004000dc06a029, 0xbc02000f207603a01a0082029, 0xdeb89941800980430200082029, 0x2e00f0070028c100071034018009a029, 0x28c0d2029, 0x7482e4152029, 0x5c01e008003e01d40e206e034015006802c, 0x1a1212408a44421ac070833c19a0a905182200c002c, 0x96014602c, 0xd4d06b01fa0cd05802a814802c, 0x4ba02c, 0x6a682800c001b80d405e02d, 0xcf3050018008002080e005e02d, 0x2080f406a02d, 0x1b67cc68500180080039010407002d, 0x6a682800c005a020007002d, 0x347c12807c83001720b704c021807002d, 0xb803c00e2068033813c09a02d, 0x6d9c2e00f004001a009a02d, 0x3881b409a02d, 0x5c01e007903881b809a02d, 0x3e81c40da02d, 0xa804c8258124033809802e, 0x25d08003401820af051827c11002e, 0x34241ae07f828c13e02e, 0x34241ae077033c14602e, 0x684815c02e, 0x6a6815c02e, 0xa804c8258124033819802e, 0x4c825812403841a202e, 0x6202f, 0xcf3050018008003e810407002f, 0x3f810407e02f, 0x37819c09e02f, 0x3881bc0ce02f, 0x7782bc11e02f, 0x6f5c13008602c0140070030, 0xb803c00fa071034019c09e030, 0xa804c824806703300c0031, 0xa800e2031, 0x1f20b90548218080034, 0xc805a0218090034, 0xdb302d010c034, 0x68f8168034, 0x6a68168034, 0x1b0bcf3030014607f03c8104070035, 0x3e81e40ea035, 0x6c2c1fe0f807303900ea035, 0x16c0a905182600b0036, 0x100068030016c0a905182600fc036, 0x68f816c036, 0x6a6816c036, 0x2300980430160070037, 0xd85e7981cc0e402080fc07a037, 0x3c81dc0ce037, 0xd8589201800a303c8180082038, 0xd8589201800a30400180082038, 0x23009804301840ae038, 0x23009804301e40ae038, 0x6d9f53422d08003f41e00e1068028013008603c81a00c0038, 0x5e010007903b01d00d0038, 0x172039, 0x679816c0b403f810407e03d, 0x1f40da03d, 0x9740da03d, 0x1f40ea03d, 0xd8588842000f907803601aa0cf06683101800a304c01c40d00670300130092040, 0x1c80e006002180c0040, 0x4900fd06082f40c0040, 0x26412e09200c0040, 0x1520a304c82040e2040, 0xf806002180f0040, 0x7002000c105f02f0140040, 0xd6384601f20e106c8300146040, 0x4900fd070030417a040, 0xd4e68fc180040, 0x6a68180040, 0x15005c00fe071034019c0a0041, 0x36ca0f004081c80c2041, 0x1a400a003e41c00b905482000c2041, 0x1b9307c02040e2041, 0x4081fc0f2041, 0x37260f007002040f2041, 0x67981fe0f8078028c102041, 0x1b0b078028c102041, 0x974182041, 0x18a045, 0x18e047, 0x1b0acc683200ce048, 0xd4e68fc190048, 0x6a68190048, 0xdeb83c019c071033813c09a049, 0x1c40a2049, 0x3881a40ce049, 0x5c01e008003881b80ce049, 0x1b0b05181c40d2049, 0xa804c825812402b809c04c, 0x1ac8067033009c04c, 0x1ac8070834409c04c, 0x4001c20dc06c03341940c405002300c004c, 0xe483841ae0d506683100c004c, 0x1ac8d4d85c01a208003881a00ce04c, 0xe603f41aa0cd065031015a04c, 0x1ac60e603f41b80d5068032415a04c, 0x8a41d80dc067033418804c, 0x1ac8d1f83e019804c, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x5c01e0080038819c09e04d, 0x1c40a204d, 0x6d9c2e00f004001a00ce04d, 0x5c01e008003f81c40ce04d, 0x9602e00f003881b80d004d, 0x33411a04d, 0x10e83781a00cf066031811c04e, 0xa804c8258124033015c04e, 0x6c2839c0ee06f032818c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x6c2819c04e, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x3881bc0ce04f, 0x3f81bc0ce04f, 0x5c01e007103701b00d0050, 0x5c01e008003881b00d0050, 0x36ce0f003e81b80d0050, 0x36ce0f004001b80d0050, 0x7081840b2051, 0x1c40c2051, 0x1af406b03500ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x3c81d40b2055, 0x1aa055, 0xd7a6b1c1ac056, 0x6c281ac056, 0x600218100058, 0x353411806082e4152058, 0x7082040c2059, 0x4081e40ea059, 0x1b2059, 0x1e00e607203800e0060, 0x1f00e607203800f0060, 0xdb3038010c060, 0x1af08003f41c20d80678248114060, 0x22d08003841b80d80680248114060, 0x25c12402e4132060, 0x7801c20de06a8334132060, 0xe484001c20d8066828c140060, 0x10007403841ae0cf06482a4140060, 0xf003841bc0dc06c0340140060, 0xf004001c20de06c0340140060, 0x1b0b11684001f20cc06482a4146060, 0xd8588b44460f90668324146060, 0xd8588b44460f906c0334146060, 0xd8588b42000d806a8340146060, 0xd858380146060, 0x25c12402e416e060, 0x2a012e03e4172060, 0x26412e0920180060, 0xcf307802000e106b83541a0060, 0x1b6715005c01e407203881b00d0061, 0xa802e007903881b80d0061, 0x1b0b05182040e2061, 0x3c81c40d2067, 0xd6067, 0x3f81c40de067, 0x1dc0de067, 0x1ac707803900e0067, 0x1c80e004081e40e2067, 0xe6067, 0x3f81e40ee067, 0x1ce067, 0x1b0b05181e40e2069, 0x1d2069, 0x1b6407503981c806a, 0x1f40ea06d, 0x1da06d, 0x1de06f, 0x6d941e40f003f01f00e4070, 0x3781b6507903c00e4070, 0x1f00f007303900f0070, 0x36ca0f807903c00f0070, 0x1b0b07803981c8070, 0x36ca0fe07e03c81e0070, 0x6d9c1e0070, 0x1b0b05182040f2071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x1ea075, 0x2040fe077, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0xd1f83e0146078, 0x1b0b07c03981c8078, 0x1b67d85828c102079, 0x1f2079, 0x1b0b07303900fc07c, 0x1fa07d, 0x6f041fc07e, 0x202081, 0xcc60248114086, 0x6798144086, 0x6082dc152086, 0x38c0e606b033818e086, 0x1b6708083e41c2086, 0x3724086, 0x8c41a00b00500238118088, 0x118834015a0a9050027411c088, 0x3b01a00cd05e02c015a0aa052028011c088, 0x114838419a0ad054828011c088, 0x7201b00d00648318188088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x324152089, 0x924172089, 0x33cc08b, 0x6b01d80bc05802b414608c, 0xe603b01b80d0066832818808c, 0x33415a08d, 0x33c15e08f, 0x6f833c18e08f, 0x33cc093, 0x7581bc0d806b834818c096, 0x492098, 0x5b82a4146099, 0x7c82a4146099, 0x5c82dc152099, 0x7201d00d50668324152099, 0x679813c09c, 0x1ec0d603c01c20dd05802b414609d, 0x70837c1ae09f, 0x67981820a1, 0x67981c20a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1ca0a3, 0x1d60a3, 0x1e60a3, 0x35ea0a3, 0x6d9b6160a3, 0x3a41620a9, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x7c83041720a9, 0x25c07483241720a9, 0x25c07c83801720a9, 0x7c83a41720a9, 0x7201d00d806803241880a9, 0x7201d00e106c032418c0a9, 0x3900f906a83341920a9, 0x4ba0ac, 0x7e83b419a0ad, 0x7f830417e0af, 0x1820b1, 0x4ca0b4, 0x8a02000fd07a03b01b80bc, 0x8b02000fd07a03b01b80bc, 0x9741da0bd, 0x4041fa0bd, 0x26412e09201c00c0, 0x8841e80dc06c03581aa0c4, 0x6a83341920c5, 0x6b833c1920c7, 0x7a01f00f007483981c80c8, 0x34419e0c9, 0x3841a20c9, 0x7281980cb, 0x72819c0cb, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x3841a20cf, 0x70837c1ae0cf, 0x7481a80d3, 0x7e83841ba0d5, 0x4041fa0dd, 0x4041fe0df, 0x5420f0, 0xdb383f81f80f2, 0x4041fa0f5, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae171, 0x37ae179, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4581ad, 0x43a1af, 0x4521af, 0x4581af, 0x4621c1, 0x43a1c7, 0x4381c9, 0x4401c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4421cb, 0x4421cd, 0x4521cf, 0x4421d3, 0x43a1d7, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4581e9, 0x4421ed, 0xa804b8258, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x1a41, 0xd7a6b1c1f00e607203500b2019, 0x6d9c2e00f004001b80d8068, 0x5c01e008003881a40ce04d, 0x6d9f3cc1e008003c81c20d806a8340140060, 0x9741da08d, 0x9401c40ce03801b80d4052006, 0x640300090040, 0x33cc0f0060826410c067, 0x6798540128054028c0ce038, 0xdebe7982020f006082e410c067, 0x1bd707c03c01720b605a02a4146098043019c0c2020, 0x6e4f31a1e008003e01c20d806782800f0060, 0x6e4f58c24811488842e00fc07c03c01c20d806a833c1920b4054828c10007803881a00c004e]
def ts : List Step := [⟨0x6e4c49022911085c01f00f006c03541920b905a02a414608003c01a00ce060,23,0x50c08f814902a802b805900b702140584088819f0320057805f80c101fe043406c00f6027006000be0121⟩, ⟨0x1bd7dc988a44421d607c03c01920b905a02a414609804001e00d00670300164040019,23,0x4a80aa815f01a200580100015019a05800d00167010804ac06c00d6017e03040b580ff021a03d809c0182⟩, ⟨0xdebee4f31a10007c03c01720b4054828c14009804001e00d00670300164040019,25,0x6000d203f005280a10342060c0bb0184030c06140cf00bf018205ac06c00ff031804300c70190021a03d809c00d6⟩, ⟨0x684835c0cf05181c40de067,3,0x18003480fc⟩, ⟨0x3727ac612406b01f00c1056828c0f0071036818008002d,9,0x1240116049808580b200b8016807d814c⟩, ⟨0x6f5f72798d08003c019e0c105c82a41460a004c01e00d006703000dc040019,50,0x2000450086029c030812702340484093009f0164028c05a80c0018806900a480510118025c0d1016402d005ac042014c025605340c8010d02bc06200b98185034605d80c3019e01ac00680b38072027e03600c6010c01fe03d809c0142⟩, ⟨0x37afb93cc684001e00cf06082e41520a305002600f006703000dc040019,24,0x242027c02200a4009603e00d28170030c067809a8136021a036007f80f60270035800d016700e404300a1013f⟩, ⟨0x6c2b3cc10007803841b00ce05802a414008603881a40ce060,33,0x1300264045c09880e1028e036c0c3817d02f206280b9817102da05b8022014902b004840c5809f008a029002580f801ec04500918129026a04d808a8164⟩, ⟨0xdebe7981e00c105c82180f0067,53,0x5d0016011402c00010330014400401090118042804b806c0344069c05f01a601ac0068037019000e401e407f80d8021a043008c80f60228048c094813802ce05ac0a601330256003c00b814d0338067401d8142027e04580cd019b010805a00b20115⟩, ⟨0x1bd7dc989201f00f005a01e40e2067030016409e03801a8080032008,20,0xa00280018010010e0524028808c01aa025c06200c1018403000b4816b029a01b80b200ee⟩, ⟨0x6b1845217007803601aa0cf064831814608803c81c40ce02d,11,0x2c802d8154034604780bb017c031806340c70157⟩, ⟨0xdebeb1b3cc25d08003c01b00d706a833c1920c104402180f20710338180070035,36,0x29c05700a50091020c01d408400b20106016407980d901d406180d5009c0292014407a0138027405ac0b6012b033403b803e807a031c04580cd816802c804540aa8157⟩, ⟨0x1bd7d8567981e00c105c82180e2067,68,0xa0041802000b202e601d4021004a02f603640240099008a048006f808c0316050c0d5815702aa02fc0d4809f00fa007c01200d600e601e8069818e019a03440c8011901e804500918129026a04dc09d016b02d80530099812b002e05340ce019d0076050809f8116033605a00b20115010200380420167001e066807701a8⟩, ⟨0x6b182000e807083601a00cf054828c14006002b0150098048,9,0x1540194051806f80de014202c80c7013b⟩, ⟨0x1b0bcf3092025010007403601a00cf05b02d01520a004402180f207103381800ac0540260120070029,25,0x70330013803c818c016201c005000a1030c06140ba00df032c039406800cc035a04e80c78191027604f00730115⟩, ⟨0x8c02d81520a304c02180b0038,2,0x3b807b⟩, ⟨0x8003e01c20d8068033c16c0a305002200c005602a0130090036,14,0x8f015502a8034006600de031c02c0050007a00f2063c0c8813b⟩, ⟨0x150099049021d0e404001c20d806b83541a00cf06482e41520a0044018009c04c,10,0x9380ba014e0550022811e0098055406f815f⟩, ⟨0x1b0bd63e79849012808003e01e00d806782e416c0b4050022010c079038819c0c005602a0138098048,28,0x8806b80ab01b102f806100c3018902e2065807280d0019803d809c0135026c04e80cd808402c8053409e00a901cc064409d8115⟩, ⟨0x1bd7cf303c019e0c105c82180e2067,59,0x53c0ae814a011602080b2809c029201d80a180a100e606b4059018e03640420041807d036003d809c013a02d804cc095819c0102003800780d6004806bc0b3801c002e02a405b00e6033a00ec0a1013f022c06680cd808402d00590060810e027806b007701a802d6064409d8115⟩, ⟨0xdebe7981e00c105c82180e2067,60,0x15a05940a4815a00ec050c0c0017f0106047c0c2807d02a8065806f00a100e601e806600a8017a02f80d980a90038030405b010e01cc04f00d600ee01ec04e009d0191027605ac0b601330338067401d8142027e003800780d6004806bc08b019b02d005900420167022a005c0cd01a8⟩, ⟨0x6b1845210007083601aa0ce06503241720a905002200c004c,10,0xcb81430154047c057815402b602c80ac017c⟩, ⟨0x1bd7db2ea684ba2290e607002000f207803841aa0cd06503241820a905002200e00500268080018008,17,0x6202960194081008f001405280a80013024a04740aa015b017205600a4809c⟩, ⟨0xdebed97534248114873038010007903c01d20e106a83381940c906082e41520a004401c00c004f0268080018008,12,0x1400480368063036c0114026014302c8053409f80b3⟩, ⟨0xdebe7981e00ce06082e410c067,81,0x11200be00a8061806800580104020009e0084012c0a38044036e00440da815a017c04d409b01330256035801200fe027403d007c813901de01c40c6018d00fa01e80c700f202e605fc0c0018502f805c00bb018602f0062007500d10102056004f801f035e005c0808114024604a406b80f6027006700ce803b028404fc08b019b02d0059008a80cb020606d000701a80108059c007819a⟩, ⟨0xd4d67984ba231080034019e0c1054828c11002e,7,0x46c098012700bc01880998149⟩, ⟨0x6f5c09e04d0178080018008,4,0x1400480598065⟩, ⟨0x6f5f3cc0f006082e410c067,69,0x6a017402ec05e01ba037200440ac80b202a8011408f004c028605540af80df037006040be017f02e606200c20186030a0630075018d02b003440c700cb013e035c08080f20206007c0da002401ac06bc0070081035006740ce014d002e00ec007812b028404fc08b019a026603d808a0123025204e00b3819b010805a00b20115⟩, ⟨0x1b93db2e7981f00f005182040e4041,7,0x260089010001fc026804b813a⟩, ⟨0x37afb65d4d67982000f006783001720a904301c805e02d,20,0xf0015c0968052006201cc0a001bc02bc00c004a8053023204540b4016a01080634049803c⟩, ⟨0x37afa9a15003e41800b9054828c10c02c,16,0x8e0350039807a035e03a00a20140028204b40b3816a01080144022804f⟩, ⟨0x37afa9acf304001e00cf05c82180ce02f,34,0x2300c901d203f409580670092019801b0035037806f8022804f00a206f408c80f4027403e409c013901de03d80b5016b033602100b40164022a024c01e01bb⟩, ⟨0x1bd7d4d67981f00f005c82180ce02c,38,0x4a010a01fe00a40640023004e0548074802b0092012c022804f00a205ac06900340256005c01b01bc012603e409c013901de03d807a0119007806ec0b5019b010805a00b20115⟩, ⟨0xdebea6b3cc0f807802e410c067,26,0x16807a004c04f80140056038000d401a01bc023203d007c8138027203bc07b016a033602100b40164022a024c01e01bb⟩, ⟨0x1bd7d4d67982000f006782e410c067,52,0x18036803201bf0252048c087812b001e053406b01af02ce04400188032008a00b8019805403180634018009500ac03d007c8138027203bc07b0014004e00b4017803c02d406f803d0141012606ec00b812d00e605000e0819b010805a00b20115⟩, ⟨0xdebea6b3cc0f006782e410c067,13,0x113038401580df0140038205a80cd808402d0059008a81bb⟩, ⟨0xdebeb1c2020f9078033c1800b9054828c10c067,41,0x4b018e01100d1817202ea05f80bd012002ae04840c601550332024806800c9003c0258040001701cc05140968118026a04d80c781910276059c0b5008401e404e009e019001ac03480898192⟩, ⟨0x37afb0b150028c100079038819c0c2038,15,0x3e8088008301e003c407580ec01e803d809c013a02d605b009e00ee⟩, ⟨0x6f5f58e101078034019e0cd060028c140079037819c0b2038,40,0x34606300bb0092030c00d0070003802b603140660163011003e806701120220020c07800f101ec063c0c8813b02d405ac0b60107027804e807a00d601dc03980e2811301e404e00b20190⟩, ⟨0x1bd706002e41520a304001f40f2071036819c0c0020,19,0x4ac073812c00f2024803e80510068020c02e008601f4063c0c8813b02d405b004200ee⟩, ⟨0x3841b00d706a834019e0cd06482200c004c,4,0x23c02ac0aa8154⟩, ⟨0x6f5f58e0f407603701b00d5068033c19a0c905e02e41520a30500218100079034019c0c004c,26,0x8e0149025004f406e00dd023c04bc00c818502f6020400e815301a007200aa0121026a04dc09d816702d802100730190⟩, ⟨0xdebe7982020f006782e410c067,56,0x9a01d002a819903920330067008302c405980a880f5020c04140e380fb007002940ca00c7038c04d007301c5016202b005b00ee021a071006b00d2022603d007b0114024604a409d0191027605a80b5816c033602100b40164037603c809c013c032006380e18115⟩, ⟨0xd85e798280100073033c1800b9054828c1000790300164098041,20,0x36004b800f8021004401f0091012b003200d401a007e006e04e004200d602680578073010f⟩, ⟨0x6f5f6179e608003c01b00d506783341800b905182000f2071034019c0c0040,38,0x8401530106072007a8154024204140cc81c7007002940ca00c7034606140bb819601ca056c07a013a02d8066c042016802c804d00af00e6016c05ac09e018c0124063c0c8813b⟩, ⟨0xdebeb1f3cc100078033c19a0c005c828c100079034019c0c0059,29,0x7d00f2020c09700ce003003300c981cc0124072c08780f6031e064409d816a02d8066c042016802c803c809c00d6016c05ac09e0190⟩, ⟨0x37afaf4d6384001d00e106783001520a004c019c0c005902a8100070019,5,0xdf0332009400d80cf⟩, ⟨0x37af9e6078033c17208604001a00ce060,43,0x2940d1819902ee052007280cc039c0630049007f002e04ac0a2812d021a073406f00b1016c03d80c78191027605ac0cd808402d0059007901380278072806b00d2037604d00af00e6022a06400c701c3⟩, ⟨0x1bd7cf303c019e0b904302000ce060,44,0x29003300cc81ce002e015406f012d009e02c40868045032a029807b804b01f0073c09a00e601e803d808a01230252064409d816a02d6066c042016802c803c809c013c032006380e181150394035806901bb⟩, ⟨0x6d9c1e00e806c035c19e0c0054828c1000710338140090040,20,0x96031c02201a302e405d40bf017a024005540ab8121031806640490135026c063c0c8813b⟩, ⟨0xdebe7981e00cf05c8218100067,41,0x7802bc021403e0096006a00d00e880d0003c020000b814002820514096810d038a032401c81d001ac034807b013b02ce05a80cd808402d005900dd80f2027004f00c8018e038604540e50192⟩, ⟨0x9401c40ce03801b80d405a029,2,0x1e803e⟩, ⟨0x6f5f3cc0f006782e410c067,72,0x400000040109013a00fc0080105011202c406200c60170028c05301990242011002281d3034606140bb8171032c039406601ce0292014403c81af00de03a00a0814502bc024009a018c002e003c047008a012402340768104013607480e5013c01e406400c701c301e804e009a81360274063c0c8813b02ce05ac0cd808402d0059008a81bb⟩, ⟨0x1bd7d6389904b024807803381460670278124040008,16,0x16004002e80c4014402980b58190018003080790138009e05240c58164⟩, ⟨0x1bd7d85ea6c4c825812408b44460f907803381920a30388130040008,12,0x1da038c00680b100ba02f40c8813b009e05240c58164⟩, ⟨0x6f5f58e26407c83c01d00d806703001520a30338100050008,27,0x39007100ed022602d00eb016f02e20110090819903aa011409a813602d606400790138017a024c095803a025a063c0c8813b⟩, ⟨0xdebeb1c1f20f006703001720a905182180ce040,31,0x100048005000c01080cc01d701ac053403c806b002e003c0378140028205140968168010801b80b20092031e030005e8093032204ec0790138⟩]
def os : List (Nat × Nat) := [(416,0x6e4c49022911085c01f00f006c03541920b905a02a414608003c01a00ce060), (417,0x1bd7dc988a44421d607c03c01920b905a02a414609804001e00d00670300164040019), (418,0xdebee4f31a10007c03c01720b4054828c14009804001e00d00670300164040019), (419,0x684835c0cf05181c40de067), (420,0x3727ac612406b01f00c1056828c0f0071036818008002d), (421,0x6f5f72798d08003c019e0c105c82a41460a004c01e00d006703000dc040019), (422,0x37afb93cc684001e00cf06082e41520a305002600f006703000dc040019), (423,0x6c2b3cc10007803841b00ce05802a414008603881a40ce060), (424,0xdebe7981e00c105c82180f0067), (425,0x1bd7dc989201f00f005a01e40e2067030016409e03801a8080032008), (426,0x6b1845217007803601aa0cf064831814608803c81c40ce02d), (427,0xdebeb1b3cc25d08003c01b00d706a833c1920c104402180f20710338180070035), (428,0x1bd7d8567981e00c105c82180e2067), (429,0x6b182000e807083601a00cf054828c14006002b0150098048), (430,0x1b0bcf3092025010007403601a00cf05b02d01520a004402180f207103381800ac0540260120070029), (431,0x8c02d81520a304c02180b0038), (432,0x8003e01c20d8068033c16c0a305002200c005602a0130090036), (433,0x150099049021d0e404001c20d806b83541a00cf06482e41520a0044018009c04c), (434,0x1b0bd63e79849012808003e01e00d806782e416c0b4050022010c079038819c0c005602a0138098048), (435,0x1bd7cf303c019e0c105c82180e2067), (436,0xdebe7981e00c105c82180e2067), (437,0x6b1845210007083601aa0ce06503241720a905002200c004c), (438,0x1bd7db2ea684ba2290e607002000f207803841aa0cd06503241820a905002200e00500268080018008), (439,0xdebed97534248114873038010007903c01d20e106a83381940c906082e41520a004401c00c004f0268080018008), (440,0xdebe7981e00ce06082e410c067), (441,0xd4d67984ba231080034019e0c1054828c11002e), (442,0x6f5c09e04d0178080018008), (443,0x6f5f3cc0f006082e410c067), (444,0x1b93db2e7981f00f005182040e4041), (445,0x37afb65d4d67982000f006783001720a904301c805e02d), (446,0x37afa9a15003e41800b9054828c10c02c), (447,0x37afa9acf304001e00cf05c82180ce02f), (448,0x1bd7d4d67981f00f005c82180ce02c), (449,0xdebea6b3cc0f807802e410c067), (450,0x1bd7d4d67982000f006782e410c067), (451,0xdebea6b3cc0f006782e410c067), (452,0xdebeb1c2020f9078033c1800b9054828c10c067), (453,0x37afb0b150028c100079038819c0c2038), (454,0x6f5f58e101078034019e0cd060028c140079037819c0b2038), (455,0x1bd706002e41520a304001f40f2071036819c0c0020), (456,0x3841b00d706a834019e0cd06482200c004c), (457,0x6f5f58e0f407603701b00d5068033c19a0c905e02e41520a30500218100079034019c0c004c), (458,0xdebe7982020f006782e410c067), (459,0xd85e798280100073033c1800b9054828c1000790300164098041), (460,0x6f5f6179e608003c01b00d506783341800b905182000f2071034019c0c0040), (461,0xdebeb1f3cc100078033c19a0c005c828c100079034019c0c0059), (462,0x37afaf4d6384001d00e106783001520a004c019c0c005902a8100070019), (463,0x37af9e6078033c17208604001a00ce060), (464,0x1bd7cf303c019e0b904302000ce060), (465,0x6d9c1e00e806c035c19e0c0054828c1000710338140090040), (466,0xdebe7981e00cf05c8218100067), (467,0x9401c40ce03801b80d405a029), (468,0x6f5f3cc0f006782e410c067), (469,0x1bd7d6389904b024807803381460670278124040008), (470,0x1bd7d85ea6c4c825812408b44460f907803381920a30388130040008), (471,0x6f5f58e26407c83c01d00d806703001520a30338100050008), (472,0xdebeb1c1f20f006703001720a905182180ce040)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 416 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2af9540a5252028e146ca2250e28493dc97c4bb25712b49464a124e92208da46522d11648664222038ff47c83dd1ed8f587a43d01e10f0074439c1cd0d0c63030d15b09d84722100dd86802ac14f07683701940be057826c11208003e81a00c4056016807c022006 else (if page<2 then 0x47723b11b68d546623251908c045ea2a515088d443a21908082f410a03100c7fb3fb9fb8fd47e63f09f70fb07d63ea9f4cfa47cc3e39ea4f1a76d3ab9d54ea874a39c1cdce5e72438b9c54e247033809ba8dbe6c935e9a34ce066f3151868be45d32cd1620b0656e else 0x626b131894c49623b0f17ecbeb5f42f9d7b6bd35e82f39798bca5e3aef9770b745b8ada96c2b605adad01672b375812ba95c6ae1569ab01544a61523a919478a3a51a287142ea0b50027f53f89ee4f426a134c99c4cda6453009624b0a5812a894b48da451208903)) else (if page<5 then (if page<4 then 0x77e3bd5de4ef0772bb85d98ec0758ba85d3ee9e74eba71d2ee9674a3a45be8deb6f3b741b92dc76e2b6f9b78dba6dcb6e1b6adb16cb3655b1ad8b6c13605ae0d6b6b1b4c1a54d2168ab4499fecfd67cb3bd9cece5671b379936c9664031f98f6c7962d31658b0c50 else 0x9f04f7e7b93799bc4dca6e136e9b0cd766b934499c4c7e5e92e495ecae65552a894a498e41b1f88fa46fe34919e8cac5fa2f71678b1457a27713889a44be0bd05882ac12a08902f80fc05e0250068013ff9fdefe27ed3f61fa6fd17e0bef9f7af9a7ca3e31f12eff) else (if page<6 then 0xbaedd6eeb5759babdd5aea1749b91dc8ae3f71db8d5c4ae23710b87dc3ae1b6eab6b59aec9962bb0c5802beb5f0ace5666af756eaadd566aa154eaa6d502a7f52ca94d49aa1d4f4a75d3429854bfa5d52e68c1450a1fd0be8313f99fbcfd67e33f09f7cfba7d13e1 else 0xd25e92b493a47d20e9033a39b8c68e3330f786bc21e0d6fc37e0befdf7afb57d8be55e72f33795bca5e4ef23790bbd5dbeed7763))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6125 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6125 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6125 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6125 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6125 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 18, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 402) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg402 : ∀ k : Fin 2, 6172 ≤ seedRef (402+k.val) ∧ seedRef (402+k.val) < 6226 ∧ seedMask (402+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (402+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 402 ≤ i) (hi : i < 404) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg402 ⟨i-402,by omega⟩
  rw [show 402+(i-402)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg404 : ∀ k : Fin 2, 6226 ≤ seedRef (404+k.val) ∧ seedRef (404+k.val) < 6310 ∧ seedMask (404+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (404+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 404 ≤ i) (hi : i < 406) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg404 ⟨i-404,by omega⟩
  rw [show 404+(i-404)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg406 : ∀ k : Fin 2, 6310 ≤ seedRef (406+k.val) ∧ seedRef (406+k.val) < 6378 ∧ seedMask (406+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (406+k.val)-6310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 406 ≤ i) (hi : i < 408) : 6310 ≤ seedRef (i) ∧ seedRef (i) < 6378 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6310) := by
  have h := origin4Pg406 ⟨i-406,by omega⟩
  rw [show 406+(i-406)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6310 ≤ i) (hi : i < 6378) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6310) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6310+(i-6310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg408 : ∀ k : Fin 2, 6560 ≤ seedRef (408+k.val) ∧ seedRef (408+k.val) < 6619 ∧ seedMask (408+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (408+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 408 ≤ i) (hi : i < 410) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg408 ⟨i-408,by omega⟩
  rw [show 408+(i-408)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg410 : ∀ k : Fin 6, 6673 ≤ seedRef (410+k.val) ∧ seedRef (410+k.val) < 6732 ∧ seedMask (410+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (410+k.val)-6673) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 410 ≤ i) (hi : i < 416) : 6673 ≤ seedRef (i) ∧ seedRef (i) < 6732 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6673) := by
  have h := origin10Pg410 ⟨i-410,by omega⟩
  rw [show 410+(i-410)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6673 ≤ i) (hi : i < 6732) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6673) := by
  simpa only [show 6673+(i-6673)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6673) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6732, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs406 : i < 406
  · by_cases hs402 : i < 402
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs404 : i < 404
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs408 : i < 408
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs410 : i < 410
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh11]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State11]
  by_cases h : i<6732
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6732 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6732) hj
    change Sat f (wantedMask (i-6732))
    rw [q]
    exact outGood f good _ hj
