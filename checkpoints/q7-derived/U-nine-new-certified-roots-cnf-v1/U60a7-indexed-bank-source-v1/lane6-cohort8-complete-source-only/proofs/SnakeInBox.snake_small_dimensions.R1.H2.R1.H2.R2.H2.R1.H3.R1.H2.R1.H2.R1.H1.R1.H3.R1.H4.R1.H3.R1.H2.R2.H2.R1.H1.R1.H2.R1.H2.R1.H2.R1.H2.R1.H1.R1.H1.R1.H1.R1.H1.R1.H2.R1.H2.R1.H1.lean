import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x6a6800c004, 0x36159e60db03e41700b2053006402e004, 0x42207803801a40cc04800a0030010005, 0x19e608c02600700350100058010005, 0x6f5c0aa04d01a8090010005, 0x6f5c0aa04401a80b4010005, 0x37ae25805a00f006e035014805c028005, 0x1a806402a005, 0x1a807402a005, 0x26412404d00e803c01c00d4032005, 0x4a015003801680a404c005, 0xdeb821808c02600b0038010007, 0xbc01e007, 0x6b1b4241ae078828c01e007, 0x2b80dc02e007, 0x1780a404e007, 0x1b80a404e007, 0x36140d6067011c074007, 0x19ba08c026010c05801c00dc014008, 0x8440a00300100038018008, 0x1bd7cdd66340c204f0180038018008, 0xdebe6e810c0500208038018008, 0xdeb813c09a030010007c018008, 0x37ae26412c09200c204101f807c018008, 0x6f5c09e0490178080018008, 0x6f5c0c204f0178080018008, 0x8c016007002000c8058028008, 0x19ba08c02600aa038010006402c008, 0x4602000e106e034017809d04c02300c0038010006402c008, 0x37af9ba04c02180c204901c00a4032008, 0x6f5f6142580f804001fe0f1074034016007001800b4040008, 0x9402a00700300148098048008, 0x4a01500380148098048008, 0x1a4052009, 0x337400b, 0x353400b, 0x361400b, 0x97025806c01e00b404800c, 0xb403a00d, 0x5680f405a00d, 0x13405a00d, 0x1ac612c03fc1e20e8060828c0e000d, 0x6f5c10207f010007c02c00e, 0x4b815c06e01780a804c00e, 0x4b815c06e01f00bc04c00e, 0xbc03e00f, 0x13c05e00f, 0xcf30a804b0248066010407a00f, 0xcdd046013008601c008002c014, 0x9a02d007803801a80c8048014, 0xd4d04d016807402080b4052014, 0x2c806402e015, 0x1a8074032015, 0x2a80d4032015, 0x12a015, 0x26c07301f00e006e016, 0x1b807c032017, 0x2b80dc032017, 0x1b80cc04e017, 0x6a68130018, 0x19bacc686601ae0c905c02d4132018, 0x492018, 0x37ae05c01a80b403a019, 0xd4d00e8042019, 0x68f82500b4054019c05a019, 0xcdd046013008602c010406a019, 0x2c815c0aa019, 0xcdd021803c01c, 0xcdd663403c01c, 0xcdd663413801c, 0x1e80d405a01d, 0x50018004101f00e005a01d, 0x1b93d4d66e80d603501800b404801e, 0xcdd663413c01e, 0x2080fc05e01f, 0x2080fc06e01f, 0x679813801f, 0xa0030008203e01a80b4052020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0x50018007d02080f8070020, 0x50018008002080f8070020, 0xd4d0104074021, 0x35380c80600120074021, 0x1cc0e40700300074021, 0xcdd02180c2021, 0xcdd66340c2021, 0xd0906b818209c047021805c022, 0x42207203501980c8022, 0x43007203501980c8022, 0x146023, 0x9601f409a03c01800b4054024, 0x5d02680b403e01e00c803c01c00d4064024, 0x10802d00e803c01c00d806a024, 0x4d016807301e00e006a024, 0x1a80b4052025, 0x5680b4056025, 0x1b80bc052027, 0x1f80bc056027, 0x1f80dc066027, 0x1a40ce027, 0xcf3096028008002080dc05a029, 0xdebe6e813008602c00d4060029, 0x1a4062029, 0x3901c00a30348180092029, 0x348194092029, 0x34819c092029, 0x3881a4092029, 0xf005181a4092029, 0x1b0b05181a4092029, 0x3881a40ca029, 0x3881a40ce029, 0x1b0b05181c40d2029, 0x1b0b078028c0d2029, 0x4a805c02b, 0x4001fa0f907403601700ad054828c11002c, 0x19ba12c040414602c, 0xcdd096014602c, 0x684815802c, 0x4ba02c, 0x2080f406a02d, 0x6a682800c005a020007002d, 0xd85e7981cc0e402080fc07a02d, 0x3e810407a02d, 0x7682b411a02d, 0x7682f415a02d, 0xa804c8258124033809802e, 0x7883b01d00cf057828c0e002e, 0x34241ae07f828c13e02e, 0x6a6835c0ff078830414602e, 0x6b81dc0be05782a814c02e, 0xd4d06b81fe0ee06082a814c02e, 0x684815c02e, 0x6a6815c02e, 0xa8415e02f, 0x4c806c033, 0xd4d03f41f20c105c028c080034, 0x1a9ad1f06d01820b8056828c128034, 0xd4d6900168034, 0x99016a035, 0x36159e607c83dc0ac036, 0x68f816c036, 0xd4d690016c036, 0xd85e7981cc0e402080fc07a037, 0x16e037, 0x1b66060021808003a, 0xcdd832009003a, 0x1a9cd1f832009003a, 0xd85033809c03a, 0xfe07e03c81d407e03e01c80d403a, 0x6a6b37603a, 0x6a6b47e03a, 0x3b, 0x40810407e03d, 0x17a03d, 0x684b3741ae05181fc08203f, 0x35341ae05b028c08203f, 0x2040fe03f, 0x17e03f, 0x4001fa0f107403401820b805682800e0040, 0x88c2000ff07883a01a00c105c02800e0040, 0xd4d030010c040, 0x2000ec06082f01700ad0518280118040, 0x10007603041780b8056828c118040, 0x10007e83341820b8056828c140040, 0xe004001f20c105a82b4140040, 0x67984601c008003c81d40c105c02b4140040, 0xe004001fa0c105c02b4140040, 0xd4d07002000fd05c02b4140040, 0x6a6838010005e02e0140040, 0xdb387c42000c105c02b4146040, 0x1fe0f906082dc146040, 0xcf307002000ff06082e015a040, 0x6a68180040, 0x1a400a003e41c00b905482000c2041, 0x35340f004302040c2041, 0x1b0b05182040c2041, 0x960182041, 0x18a045, 0x18e047, 0x1ac80788344098048, 0x6a68190048, 0x4001d80e106e036019a0c405002300c004c, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0xd646a6c19c04e, 0x4081840b2051, 0xdb3035010c054, 0x6c281a8054, 0x6c281ac056, 0x4081840ba059, 0x1b2059, 0x1b3807203800c8060, 0xdb303c01cc0e407001c00d4060, 0x70028c0e6060, 0xe005181f80f8060, 0xdb3038010c060, 0x8b42000ff07083601a00a004e0248114060, 0x22d08003841b80d80680248114060, 0x1fa0f907a03841b00cd05e02b4140060, 0x33cc1e008003841b00d706a8340140060, 0xf004001c20de06c0340140060, 0xd858380146060, 0x1b0b07303901c0060, 0x1e00e607201c00cc064, 0x1fc0fc07801c00cc064, 0x1bd6d9b83980cc064, 0x6cd8146064, 0x1d40d2065, 0x6d90146065, 0xdc9ece41cc066, 0x7881c40da069, 0x7881c40de069, 0x1d2069, 0x1b6407503981c806a, 0x78028c0e006b, 0xdc983f81f806b, 0x6d941e40f003f01f00e4070, 0x6d941f80f207801f00e4070, 0x3781b6507903c00e4070, 0x35340ff07802180f8070, 0x2000fd07883a01a00bc056828c118070, 0x6d9c4c825812407c02000f2074034015a070, 0x12c07c02000f10740334160070, 0xd8589904b02480f804001e40f10740340160070, 0x23008003f81f80f207883a0160070, 0x7c02000ff07883a019e070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x36ca10107c83c81c2070, 0x36ca0fe07e03c81e0070, 0x6d9c1e0070, 0x542070, 0xa801e2071, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0xfa073, 0xdb367a010c073, 0xdc983f81f8073, 0x2040fa075, 0x1f2079, 0x1b0b07303900fc07c, 0xde06e4c1f807c, 0x1fa07d, 0x6f041fc07e, 0x202081, 0x3901c607403981a00ce0648310110086, 0x32c0d604f026012e086, 0x32c0d605b026012e086, 0x6082e0152086, 0x1a9a11083f81f8086, 0x3724086, 0x146087, 0x7201d00d8068032418c088, 0x11e089, 0x324132089, 0x1a2089, 0x22104f027012408a, 0x14608b, 0x8841b80bc050027412808c, 0x11e08d, 0x2b413a08d, 0x1a208d, 0x8b41bc0be050027c12c08e, 0x146093, 0x3280f90708364138095, 0x9941ea095, 0x6d81ec0be05b82c814c096, 0x37c13e097, 0x492098, 0x36c0c105b828c13e099, 0x36c0f906b82dc146099, 0x7c82e416a099, 0x7c82e416e099, 0x7c8304172099, 0x7201f20e80680324188099, 0x3900f9078832418c099, 0x7c8364192099, 0x7c83841b2099, 0xcdd663413c09c, 0x679813c09c, 0x13e09d, 0x6b01fa0ec05802b414609d, 0x6082f415a09d, 0x7e830417a09d, 0x7083741aa09d, 0x6082fc15e09f, 0x7f830417e09f, 0x12c07001fe0f106082e015e0a0, 0x11083041460a1, 0xd4d03041460a1, 0x6a681c20a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0xcf3096036a10006082e015a0a3, 0x1660a3, 0xd4d096038010006082f81700a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1b0b08083e41e20a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x3c01580a8, 0x4b20a8, 0x4ba0ac, 0x3c41620ad, 0x7e830417a0ad, 0x3880f1076836418a0ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x7f83c41de0af, 0x1820b1, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x7c82e416e0b5, 0x7c83041720b5, 0x7c83d41720b5, 0x7c83041720b7, 0x7c83dc1720b7, 0x7e02000f907b03a01aa0b8, 0xfc04001fe0f907403601ae0b8, 0x7e01fe0f907783a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e01fa0f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x8083e41820b9, 0x9741da0bd, 0x3fc1de0bf, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x6a83341920c5, 0x34419e0c9, 0x3841a20c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x3b80fc07003741a80cc, 0x3c41c20d1, 0x7e83e41ea0d5, 0x1f80fb03f41f20ed07403981b00d6, 0x7e02000f907b03d01d00d8, 0x3f41ea0dd, 0x3fc1de0df, 0x8083f41f20e1, 0x8083fc1f20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x22107f03f01e40ea, 0x23007f03f01e40ea, 0x3fc1ee0ef, 0x5420f0, 0x8083f41f20f1, 0x8083fc1f20f1, 0xdb383f81f80f2, 0xdeb6e4c1fc0fc, 0x420119, 0x37ae119, 0x37ae129, 0x42212b, 0x37ae12d, 0x37ae12f, 0x432133, 0x420135, 0x37ae135, 0x37ae137, 0x37ae141, 0x420175, 0x442195, 0x43a197, 0x45a199, 0x4421ad, 0x43a1af, 0x4401af, 0x4521af, 0x4581af, 0x4621af, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4521c7, 0x4521c9, 0x4421dd, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x4441f9, 0x4501f9, 0x4601f9, 0xa844b8248, 0xa804b8258, 0x542265, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x7c028c0d2029, 0x3680c805c02b414609d03480d0052018, 0x3580fd07882b414609d, 0x1fc0fc064028c0d2029, 0x1fc0fc05181c40d2029, 0x6a681fa0f907403241700b7056828c080018, 0xdb3897438010007883a01820b805181c0090040, 0x5181a4072029, 0x1800b805181a4080029, 0x1b67d85e6e81f20e806c03001700a30380104078038, 0xf907903c41d80ea07403401780ad0550290118070, 0x1b930f803e41e20ec074034018007002080f0070020, 0x66e82800f0070030014606002080e005a020, 0x1bd6078028c0d2029, 0x37afa9a12e83c010c0710308104070008, 0xd4d69002680b4039810405a029, 0x36cb9bacc685001e40f006002000e407002080e005a020, 0x1920c005c028c0d2029, 0xd4d03841b00c805c028c0d2029, 0x35340c005c028c0d2029, 0x1ac7cdd03e41b20c00518104070020, 0xf907903c41d80ea07403401780ad05502900e002c, 0x1c20c005c028c0d2029, 0x10007f83e41d00d805f02e016e0a3]
def ts : List Step := [⟨0xc005c028c0d2029,50,0x8181b700ea04f40d281b9026e023c03c0077012201f00500053016403380dc009c035606d80cd019c00aa025404a0177026001bc039007302c804d40d0019e036a06cc0d500d8025a049c094812e025e04c40cf81a1026806880d4809a⟩, ⟨0x10007e83c41d00c105c028c140070,12,0x2120290050813d027402cc09c019801d604dc07e00ff⟩, ⟨0x6c2c35c0ff078834419c0a302400c005a008,24,0x94020800b801a00ae067005e00ce0052025404a00b702b602d80ab00ff0264067c0d0813402c804b4097009a⟩, ⟨0x3617ac8cc683e41cc0e406c83381980c805b02b810c04801c00c005a008,20,0x19c005408c802f00260218014808f0338008c05e00b9012a025005b819f02dc0590061009a⟩, ⟨0x1b0b05c028c0d2029,75,0x418082010d0214038407d815a022004040ac0159023003e40de813b0298051c0a4814f02ce04f80b0007e029c039c07301bc01ca02b40b581bb032c05e80bf8189031404900c5818801c4061c0c30183030a061005601a8027001e40cc00eb026001bc0390073026a03600348022025a0414085812e026204c80d08134034406a409f80b3026e03f007f81ba⟩, ⟨0x1b0a07f83e41e20e806483041700a303800e0060008,45,0x1402da0100009803c005e02ec08c00c2012c052405d00e501ce0388041818f02fe06500c280900054028805700ad026604fc0598025013004940cd019c013206780d0015002700660075813701f803fc0ab009a⟩, ⟨0xd8503e41e20e806483041700a303800e0060008,25,0x7f01cc02ac0c7018402ca06fc0ab012f026202cc03b8098037604940cf01a002a004e00cc00eb026e03f007f809a⟩, ⟨0x1e20b805181c00d2029,61,0x1b4021801a804581a30080016003080190040025803180e50106063c0bf817902de06140c2009001a2034801500ae015a01b003581a5016e07000950138033006ec07580d800d20088096812e026404cc0d480b3024a01dc04c013701f803fc0cd019c013206780d001be02a006e80d1009a⟩, ⟨0x3fc1e20b8056828c0d2029,44,0x1c00b00008062001600800318088010605fc0c280ae00d200880d48077013006680ce009902a003b006b816f02e4034403880d200e007040970090015a02cc09b80fc01fe06880dd019e034006f8099809a⟩, ⟨0x7041fe0f105c028c0d2029,53,0xc001c000401d000b0180018c05a81480106045c0cb017f0314061c0c280d8004406a403b8098033802640a8016f01a201c40690070025c024005680b3026e03f007f81ba026600f808c0110032e04e00e100ec016e01b40e0819e034006f80d1009a⟩, ⟨0x1fe0f105c028c0d2029,35,0xb401700630094021c09100a0024604b00e18090015a04c809980b3026e03f007f8098024a06780d001be02a006e80d100d702e4034403880d200e00704097009a⟩, ⟨0x1a9acc6870025810007e83041700a0036010005a024,10,0x138046004c04e008f809c015402ac04c009a⟩, ⟨0x4920f105c028c0d2029,66,0x4700430022006c0010001006c001805f815c016805280a5811602300100088003e01b004a0095819a033802640ab00b700da05b8010816f035200880c501850304060c0cb0187038a018404501a6038805c4068807101a401c009700d6038205400d10077013004940cf01a0037c02cc09b80fc01fe06e8099009a⟩, ⟨0xf105c028c0d2029,69,0x5e011205e00b9806300b4016c03000590092011c083804d008c02940d2013d027404e00cb81c602fe05f00c28184038a00840468061011403d80d301c402ea05c40b7819901a2034806b00ec00e201c00e0815000d2008802e012e026403f807981a2035202cc0928077013004dc07e01ba01fe06680ce0099033c06800df009a⟩, ⟨0x36141f808003f41f20e805c016406c019,13,0xbf00860570047014a029603080cd019c013206780d0009a⟩, ⟨0x4001fa0b805181a406c029,44,0x23a057408d81120222046003401c8034e024006c0069025c04cc09f80980334067004c81af016e01b804501a202f806100c10193030606580c380a9026c071c092819e034006f8059813701f803fc0dd009a⟩, ⟨0x2000fd05c028c0d2029,38,0xa5015c02ae02fc0028000002207240cb00210174061c03080a60152022806c0022034406a4059812500ee026009b813601f806e807f80b700dc06780d001be02de06bc0e3809a⟩, ⟨0x35342300fc04001f80f907903a81d00d806082e015a0aa053028008002e,10,0xbf8085030a052405401660334067004c809a⟩, ⟨0xd4d07002000c105c02bc15a0a3,13,0x11a0242047809600ab026402cc09b80fc01fe0260092809a⟩, ⟨0x4001700a303480dc052027,36,0x26046006101cb032c061c0e6008700c603600110128025204bc09881a2035202cc09b80250130049409b00fc037403fc05b806e033c06800df016e035e071c0e5009a⟩, ⟨0x2000b805181a4052027,21,0xd401a003a40d300ad01200734033013102660688059813701f803fc0dd019e034006f80e381ca⟩, ⟨0x1b0acc686d83300f906482e016a0b205300dc02e004,13,0x3d00780300001000f013006680ce0099000206780d0009a⟩, ⟨0xdebec284601c808003fc1f80f907903a81d00c906082e015a0aa05302801320860130058010007,17,0x1540200004805a800c001a05200e58118020402cc09b80fc033c06800cb009a⟩, ⟨0x10005c028c0d2029,61,0x40006200f00e801cf012002b40bd8182031403f40c38186030606140c20037014e022c046000100c2002c01001ce039404a806c0069004404a0094812b025e04c40990133034406a4059812500ee026009b819a0338026409b00fc037403fc05b806e033c06800df016f02dc06bc0e3809a⟩, ⟨0x5c028c0d2029,16,0x1b2036c07481a602a405440e881c7037404b4097012f026203f807f81a2⟩, ⟨0x2020fe07e028c0d2029,40,0xfa01d804b8137013a0670058005100a6026404c00c700ac067807401a001b205f8049816302ee036c078816502d606980b6012d025c04bc098813301fc03fc0d480f8029a06880e9009a⟩, ⟨0xd4d05001fe0f907803801720a304001c008203d,14,0x9b8077016001f406200df01b403a809680ff025c04cc04c009a⟩, ⟨0x10107f828c0d2029,32,0x26e066005801b001860354038807003a80144057819e02ee068002b01af00e605a00b1016a004404b4097013301fc03fc0d480f8029a06880e9009a⟩, ⟨0x10105181c40d2029,30,0x9b8198016006c006180d500e201c0011012d025c04cc07f00ff035203e00b0816802ee06bc057819e034001cc0b481d303aa05340d101d2⟩, ⟨0x80828c0d2029,37,0x77026e06c805800d901e0031006d00ea03ac02bc04c019e02ee068002b01af00e605840b481d303aa053407c012d01fe04b809781310264066c0ce8133034406a40e9009a⟩, ⟨0x6a6b4802580a003e417208002080e005a029,9,0x900284019c03d819a03380264059809a⟩, ⟨0x37afa9a12c02dc1460700348184082029,41,0x810278020005d0029010e00600258045007e0304021004e0118050401e01100284045006c0022026404e00cc00eb02dc02cc02a00b101fe068005901d802ee01dc04c01d203520688099809a⟩, ⟨0xdebea6b4800b4054021808203801b80b4052008,20,0x1200000190044002201940260021009c018403d008c013005bc0ba8177016604dc02a009a⟩, ⟨0x37afb0ad4d09602000f907883a01a00b605182040e004101f80e0060008,20,0x27a03900d6801f0322060404f009b026203f807f8077013002cc02a013902700660075809a⟩, ⟨0x1bd7d4d02a01460700348184082029,54,0x9e01ac0060042000b004600500270024004f03b6055805b80bd003c004c01e01100226076804801d9016402c406c0069004403fc0938129025e04c409901d7004806680ce009902700660075816e016601500ec017700ee026009b81d203520688099809a⟩, ⟨0x6d9f3742580a004001e20e8068028c0e407002080f8070020,15,0x38008400ed008c02700290048009e04c409900770270066007580b3⟩, ⟨0x1bd7d4d03801500a303801a4082029,61,0x84027c021c008002102fa0004030818d001402300a0803c0220007c0790142022803dc06301db013e026c05001dd02ac03b809c80b7018a031c0d7006a019a03600348022025a03fc09401290262075c09c019801d605bc0ba80b300a807600bb8077013004dc0e901a9034404cc0ee009a⟩, ⟨0x19e60f884001f20f607403901c20d806802f816e0b40590298140098049022810c060,18,0x6580fa0280057c087815e019804380ca80c9031806080bd0192031e06400c6818e⟩, ⟨0x1bd7dc9ec284b01f008003f01e20e806802d010207e03800fc07803801b00d406002d0138090040008,17,0x17000be01d003200f200ba03d405d00f7003e06800b880e2027204e00cc00eb⟩, ⟨0x37af9e612c04001f20f607903c41d00e4070836016e0b40590298140098049022810c081038018008203f01c00d406002d0138090040008,19,0x38c0f0013d035a077c0ad813901fc04e00cc00eb012404400a0805000f402cc0bb80a0⟩, ⟨0x1bd7d4d02dc1500a303801a4082029,87,0x2e00a9807f0174007402e8120021001d00080046017e05c00008034006a00d802f800a006603700aa80d301b202dc0d000cf01b401b803981e100420140061004e00c201e80210041036202300a0803c022005180a10114012403600348022025a03fc082810b025004ac097012f026204c80eb819a0338026409c019801d605bc0b7017102ea02cc02a01d802ee01dc04c013703a406a40d1013303b804980ef009a⟩, ⟨0xde0ea682000e106c034016c0a3040818008203f,16,0x2380320025018001ee013004f009f020a042c0990098024c0240099809a⟩, ⟨0xdebea684b024807a03c01c20d805b028c0e00690300104052019,48,0x6000ac01c80ca01b80374022809c00a4012002781e301bc055406c80f0016e0368075006e025a03fc097012f026204c80cd819d03ae06680ce00990270066007580b300a807600bb8077013007480d481a2024c0240099809a⟩, ⟨0x37af9ba12c04001e20e8070828c130070030010407c03801b8080032008,27,0x48005f00ed003a007001c00e000720420022804601380148024004f01fe04c4099007702700660075816e02ec05dc059815b⟩, ⟨0xdebea681500a303801a4082029,42,0x7780ee01e804d40f181db013e07940ad81e40184004c01e01100288044c0ed009003c407780ee01d800a803600348022025a03fc0970131026606880d481d203ae009003b8137013005b80bb809a⟩, ⟨0x6f5f5340a805181c00d2029,34,0x238044000e00e4004000400000044010806100800240046003c028a050c08a80a303cc05b80b7802201fe04cc0d101a903a406680ce009900ee04dc04c009a⟩, ⟨0x5a01e00e006902400f007003701a809c04801700a0030010005,5,0x1740064000c01d8066⟩]
def os : List (Nat × Nat) := [(442,0xc005c028c0d2029), (443,0x10007e83c41d00c105c028c140070), (444,0x6c2c35c0ff078834419c0a302400c005a008), (445,0x3617ac8cc683e41cc0e406c83381980c805b02b810c04801c00c005a008), (446,0x1b0b05c028c0d2029), (447,0x1b0a07f83e41e20e806483041700a303800e0060008), (448,0xd8503e41e20e806483041700a303800e0060008), (449,0x1e20b805181c00d2029), (450,0x3fc1e20b8056828c0d2029), (451,0x7041fe0f105c028c0d2029), (452,0x1fe0f105c028c0d2029), (453,0x1a9acc6870025810007e83041700a0036010005a024), (454,0x4920f105c028c0d2029), (455,0xf105c028c0d2029), (456,0x36141f808003f41f20e805c016406c019), (457,0x4001fa0b805181a406c029), (458,0x2000fd05c028c0d2029), (459,0x35342300fc04001f80f907903a81d00d806082e015a0aa053028008002e), (460,0xd4d07002000c105c02bc15a0a3), (461,0x4001700a303480dc052027), (462,0x2000b805181a4052027), (463,0x1b0acc686d83300f906482e016a0b205300dc02e004), (464,0xdebec284601c808003fc1f80f907903a81d00c906082e015a0aa05302801320860130058010007), (465,0x10005c028c0d2029), (466,0x5c028c0d2029), (467,0x2020fe07e028c0d2029), (468,0xd4d05001fe0f907803801720a304001c008203d), (469,0x10107f828c0d2029), (470,0x10105181c40d2029), (471,0x80828c0d2029), (472,0x6a6b4802580a003e417208002080e005a029), (473,0x37afa9a12c02dc1460700348184082029), (474,0xdebea6b4800b4054021808203801b80b4052008), (475,0x37afb0ad4d09602000f907883a01a00b605182040e004101f80e0060008), (476,0x1bd7d4d02a01460700348184082029), (477,0x6d9f3742580a004001e20e8068028c0e407002080f8070020), (478,0x1bd7d4d03801500a303801a4082029), (479,0x19e60f884001f20f607403901c20d806802f816e0b40590298140098049022810c060), (480,0x1bd7dc9ec284b01f008003f01e20e806802d010207e03800fc07803801b00d406002d0138090040008), (481,0x37af9e612c04001f20f607903c41d00e4070836016e0b40590298140098049022810c081038018008203f01c00d406002d0138090040008), (482,0x1bd7d4d02dc1500a303801a4082029), (483,0xde0ea682000e106c034016c0a3040818008203f), (484,0xdebea684b024807a03c01c20d805b028c0e00690300104052019), (485,0x37af9ba12c04001e20e8070828c130070030010407c03801b8080032008), (486,0xdebea681500a303801a4082029), (487,0x6f5f5340a805181c00d2029), (488,0x5a01e00e006902400f007003701a809c04801700a0030010005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 442 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x22991388904431cf0e587263881bb0d5069e34a19b0ca86282f61790b6c57a2b915a0aa853829b14689b848424112008543561a80d0064c3081820b4856c2b41540a7052429014209d8494234119089042420c0fb04601c80d006502d811007a034015804801600a else (if page<2 then 0x454a27d0cc865430214908283d41820bd03a7fd3f39f68fa47ce3da1eccf607ad3d61ea0eb675639f1ba4dc66dc3649a88d2e6833411a00cf466c32d1960c7c62d3151840c1860b2e69730b925c82e29684b3c58d2c495e0ad85462a214d4a5052227c12c494e47c else 0x6de36ddae0d2465932c195cc535faaf8d7b8bc25c72d516a6b5259cacb9650b2758fac5d62ab14589ac2d5f8afb57a2ba15ceacb5652b11582ab6555aa8953ea9e53f29994baa5c523a7c93cc9dc4eda74939a9a14b0a52526a916479a3c91de8ed475a3a117e8b5)) else (if page<5 then (if page<4 then 0x8ba44061ff0e9869c34a1790b885842ae1510a184e41c60cf064831417e0b905a81c40da05f029811c086028ffc7fb3fc9fcafc67d8be9df4afa47c73e0defaf777b43d99e8ef367943c6de1cefc77cba75d12e8373e3995ca0e4d72138f9c6ee2470eb7f9bd4dd2 else 0xa6a532a96f4b1a5752b69454a1a3051667ff3fe9fecfee7f53f99fc4fde7ed3f39f84faa7d13e29f0cf3a76b3b49d54e827353889c14dfa6f73749b4cda26c735d9accd5e6a734f9a64cee6573279844b925b12c3945c9764a7236917487642f20b903c7ee3e71eb) else (if page<6 then 0xbd3de96f4979fbc35df2eef75fb785b5eda16cdb64db0ed796b3b57da72d33688b3cd9deced674b395992cc1636b1a58bec5d61cb0d583ac07602af55716b695b3ad8d6bab5b5aaaba559aacb560aa65506a5b529a92d492a43519a8c5412a074efa77539a9c94e1 else 0x324f926c92e48f24591cc8de46322590ec86e40f1e78e7c70e36718d8b7c54e2a314589fc4ee24f0d786ac34e1a30cb864c31e18b0a9851c266113085841c1ce0d3065831c1860bb05b819c055f7afb17d0be75f36f997cabe4dedaf537a8))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 34, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6264 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 418) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg418 : ∀ k : Fin 6, 6264 ≤ seedRef (418+k.val) ∧ seedRef (418+k.val) < 6320 ∧ seedMask (418+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (418+k.val)-6264) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 418 ≤ i) (hi : i < 424) : 6264 ≤ seedRef (i) ∧ seedRef (i) < 6320 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6264) := by
  have h := origin1Pg418 ⟨i-418,by omega⟩
  rw [show 418+(i-418)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6264 ≤ i) (hi : i < 6320) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6264) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 6264+(i-6264)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6264) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg424 : ∀ k : Fin 5, 6320 ≤ seedRef (424+k.val) ∧ seedRef (424+k.val) < 6379 ∧ seedMask (424+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (424+k.val)-6320) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 424 ≤ i) (hi : i < 429) : 6320 ≤ seedRef (i) ∧ seedRef (i) < 6379 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6320) := by
  have h := origin2Pg424 ⟨i-424,by omega⟩
  rw [show 424+(i-424)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6320 ≤ i) (hi : i < 6379) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6320) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6320+(i-6320)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6320) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg429 : ∀ k : Fin 13, 6379 ≤ seedRef (429+k.val) ∧ seedRef (429+k.val) < 6440 ∧ seedMask (429+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (429+k.val)-6379) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 429 ≤ i) (hi : i < 442) : 6379 ≤ seedRef (i) ∧ seedRef (i) < 6440 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6379) := by
  have h := origin3Pg429 ⟨i-429,by omega⟩
  rw [show 429+(i-429)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6379 ≤ i) (hi : i < 6440) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6379) := by
  simpa only [show 6379+(i-6379)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6379) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6440, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs424 : i < 424
  · by_cases hs418 : i < 418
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
  · by_cases hs429 : i < 429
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4]
  by_cases h : i<6440
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6440 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6440) hj
    change Sat f (wantedMask (i-6440))
    rw [q]
    exact outGood f good _ hj
