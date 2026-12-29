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
def ws : List Nat := [0x22009002800c004, 0x66e800c004, 0x6a6800c004, 0x6e02200c805c014004, 0x1900b602400e806c004, 0x85408802400a0030010005, 0x1bd705a01e00c204801c00d405a02400e8050010005, 0x19e608c02600700350100058010005, 0x6f5c0880350148064018005, 0xb401a005, 0x41204401680a4028005, 0x37ae04401680a4028005, 0xe806402a005, 0x1a806402a005, 0x1a807402a005, 0x2a80d402a005, 0x26412404d00e803c01c00d4032005, 0x6f5c0b8035016808003a005, 0x1680a404a005, 0x1ac8d4d853019807d0328184088005, 0xdeb821808c02600b0038010007, 0x7c01e007, 0x2b806402e007, 0x1780a404e007, 0x1b80a404e007, 0x2b813c08e007, 0x19ba08c026010c05801c00dc014008, 0x8540a00300100038018008, 0x1bd7cdd66340c204f0180038018008, 0x6f5c0c204f0178080018008, 0x1bd712c09200a004d014808001c008, 0x8c026007002000c8058028008, 0x11804c00dc06a02000f8064028008, 0x8c02600ae0380100064028008, 0x19ba08c02600aa038010006402c008, 0x4602000e106e034017809d04c02300c0038010006402c008, 0x9402a00700300148098048008, 0x4a01500380148098048008, 0xd1f04a01f20b904c80bc048008, 0x9402a00ce04101a80b4052008, 0x348012807c82e413206701a80c0052008, 0xdeb046014609802c00dc052008, 0x1a4052009, 0x337400b, 0x353400b, 0x8240b803c010007402800c, 0x9601b007803001680a804800c, 0x19ba08c028c13003801b807803200d, 0xcdd00b403c00d, 0x5680b404a00d, 0x1ac612c03fc1e20e8060828c0e000d, 0xcdd0460130035014807c03200f, 0x11e00f, 0x66381300920450218030012, 0x33d198e04c0218030012, 0x3374013, 0xcdd046013008601c008002c014, 0x6f5c1800b402080f006e035012008002e014, 0xdb382d015003c01c00d806a02d0148088032014, 0x9a02d00e803c01c00d4048014, 0xdb382d010207e01c00d4048014, 0xd4d04d016807402080b4052014, 0x347c0b605a006402e015, 0x1a8074032015, 0x2a80d4032015, 0x12a015, 0x1b807c032017, 0xfc03e017, 0x1a9c0600260080018, 0x6a68130018, 0x492018, 0x37ae05c01a80b403a019, 0x35e9ac708c03581a809801a80a4040019, 0xd4d00e8042019, 0xcdd0218042019, 0xcdd6634042019, 0x4a015006701a80b4052019, 0x96028004101f00f0052019, 0x68f82500b4054019c05a019, 0x19ba0a0030010c08003f810406a019, 0x1bd7d4de6e815a0a304681f406a019, 0x66e82300980308154070019, 0x35e9ac706b03500b2019, 0xcdd021803c01c, 0xcdd663403c01c, 0xcdd663413801c, 0x1e80d405a01d, 0x2b014403c01900ba05902b012008a01d, 0x2080fc05e01f, 0x2080fc06e01f, 0x679813801f, 0xa0030008203e01a80b4052020, 0xa0030010004101a80b4052020, 0xa0030010007d02080d4052020, 0xd4d050018003701a80bc05a020, 0x6d9f37598d0a0030010007202080e005a020, 0x37adb930a0030010c08002080e005a020, 0x34241ae0a0030014604101e00dc06a020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0x50018008002080f0070020, 0xdc984a41fc0c002080f0070020, 0x35380c80600120074021, 0x1cc0e40700300074021, 0xd4d0300074021, 0xcdd0218082021, 0xcdd02180c2021, 0x30016808602000e8068022, 0x1900b40430120068022, 0x1900c00430120080022, 0x146023, 0x9a02d00e803c01c00d4064024, 0x3480a404e025, 0x1a80b4052025, 0x5481a4052025, 0x5680f405a025, 0x1a40ca025, 0x1b80bc052027, 0x5481a4052027, 0x1f80dc066027, 0x1a40ce027, 0xdebe6e813008602c00d4060029, 0x1a4062029, 0x35359ba0a0030010003a01c00dc06a029, 0x36cc0a303501a4092029, 0x1b0b05181a4092029, 0x1b0b078028c0d2029, 0x4a805c02b, 0x6b01780ad055029011802c, 0xcdd096014602c, 0x684815802c, 0x4ba02c, 0x2080f406a02d, 0x3e80f406a02d, 0x7682f415a02d, 0xa804c8258124033809802e, 0x4c825812401840a202e, 0x6b81dc0be05782a814c02e, 0x684815c02e, 0xa804c8258124033819802e, 0x2080fc06e02f, 0x1a4005b02d006c034, 0xd20684c168034, 0xd4d6900168034, 0x4ca034, 0xd20684c16c036, 0x68f816c036, 0xd4d690016c036, 0x34241ae051810407e037, 0x16e037, 0x66e823009804301840ae038, 0x1a9cd1f830008003a, 0x1a9cd1f832009003a, 0xdb367a01d408603501980c803a, 0x1b66d63ea6810c03a, 0x6a6b37603a, 0x6a6b47e03a, 0x3b, 0x6f5c10007d03a01b00b803c, 0x40810407e03d, 0x17a03d, 0x2040fe03f, 0x17e03f, 0xfc06002180fe040, 0x7e03000fe040, 0x6a68180040, 0x1b0b05182040c2041, 0x37ad9ba05c826010c041, 0x7c8304172041, 0x1a40ca045, 0x18a045, 0x1a40ce047, 0x18e047, 0x5600f006002c81580a8048, 0x5a00f007003481980c8048, 0x6a68190048, 0xd646a6c19804c, 0x6b1819804c, 0x1840a204d, 0xd646a6c19c04e, 0x1ac806703300c2051, 0x2e807c03c01d40c8054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x3a81740b2055, 0x66e81f20c105c82180c2055, 0xd7a6b1c1ac056, 0x7081840ba059, 0x7082040c2059, 0x1b2059, 0x1f40ea05d, 0x2040fa05d, 0xdeb038010c060, 0xcf308b42000fd07083601ae0d00500248114060, 0x22d08003841b80d80680248114060, 0xff07c83a01c20d706802d4140060, 0xf004001c20de06c0340140060, 0xd858380146060, 0x2a012e03e4172060, 0x1b0b07303901c0060, 0xdebe6e84620e0068028011c061, 0x9601c2061, 0xd85828c0cc064, 0x1b0b07303900cc064, 0x1b40d2065, 0x1d40d2065, 0xe6065, 0xe6067, 0x1d2069, 0x37ac06b, 0x2040fa06d, 0x1da06d, 0xdeb03c010c070, 0x2000fd07883a01a00bc056828c118070, 0x6d9c4c825812407c02000f2074034015a070, 0xd8589904b02480f804001f20f20788324160070, 0xd8589904b02480f804001e40f10740340160070, 0x9904b02480f804001fe0f10740340160070, 0x6d9c162070, 0x7c02000ff07883a019e070, 0x6d9c3e010007603a01a0070, 0x7c02000f107703a01a0070, 0x542070, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x2040fa075, 0x1ea075, 0x1f2079, 0xd85828c0fc07c, 0x1b0b07303900fc07c, 0xdeb6e4c0fc07c, 0x1fa07d, 0xd8583f414607e, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0x32c0b604f026012e086, 0x1bd607c82e4152086, 0x1bd607c82e416a086, 0x3724086, 0x146087, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x11e089, 0x142089, 0x14608b, 0x8841b80bc050027412808c, 0x2b413a08d, 0x3901c407403901b00d4068032415a08d, 0x33c15e08f, 0x7201f20f106c032418c08f, 0x146093, 0xeb07481ec0f206f035c18c096, 0x6e01800b905b02d0150098, 0x492098, 0xcdd6634142099, 0x7c82e4152099, 0x7c82e416a099, 0x7c82e416e099, 0x7c8304172099, 0x7c8364172099, 0x7201f20e80680324188099, 0x13e09d, 0x6082f415a09d, 0x7083741aa09d, 0xd4d03041460a1, 0xcdd66341820a1, 0xcdd66341c20a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x4b20a8, 0x15007c02000fd078832415a0a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x7c83041720a9, 0x25c07c83801720a9, 0x7201d00d806803241880a9, 0x3900f106c032418c0a9, 0x4ba0ac, 0x3c41620ad, 0x7883b419a0ad, 0x7e83c41da0ad, 0x7f82fc16e0af, 0x7f83c41de0af, 0x4ca0b4, 0x7c82e416e0b5, 0x7c83041720b5, 0x7e02000f907b03a01b00b5, 0x7c83041720b7, 0x7c83dc1720b7, 0x3f41ba0bd, 0x3f41ea0bd, 0x6a83341920c5, 0x6b833c1920c7, 0x3c41a20c9, 0x7c83841b20c9, 0x3c41c20d1, 0x1f80fa03fc1f20e8072037c1b00d4, 0x7e83e41ea0d5, 0x7f83e41ee0d7, 0x7e02000f907b03d01d00d8, 0x3fc1de0df, 0xdeb6c2c1cc0e4, 0x3fc1ee0ef, 0xdb383f81f80f2, 0xdeb6e4c1fc0fc, 0x410119, 0x420119, 0x37ae119, 0x408129, 0x410129, 0x422129, 0x428129, 0x37ae129, 0x40a12b, 0x41212b, 0x41212d, 0x428135, 0x37ae135, 0x410141, 0x420141, 0x37ae141, 0x412145, 0x37ae14d, 0x42a159, 0x422169, 0x428175, 0x43a197, 0x4421ad, 0x43a1af, 0x4581af, 0x4621af, 0x4621b9, 0x4421c5, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4421d3, 0x43a1d7, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4501f9, 0xa804b8258, 0x337598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adb67, 0xdebe6e813007f01c00dc06a029013008003e019, 0x7c028c0d2029, 0x3580fd07882b414609d, 0x5181a4072029, 0x35e9ac7cdd04601f20d90648218070020, 0x1b67d8588b42000d806a8340146060, 0x1b67d8588b42000d806a83401800a303f010407002d, 0xf907903c41d80ea07403401780ad0550290118070, 0x1ac7cdd03e41b20c00518104070020, 0x5c028c0d2029, 0x80828c0d2029, 0x6d9f3742580a004001e20e8068028c0e407002080f8070020, 0x37af9ba12c04001e20e8070828c130070030010407c03801b8080032008, 0x6f5f5340a805181c00d2029, 0x5a01e00e006902400f007003701a809c04801700a0030010005]
def ts : List Step := [⟨0x1a9a08c03041500a303801a405201e,44,0xae02a40a6800a005a052c0a0813f004806000018021007000fc02b0053006001e803700e302ea00b003e00d102e201c404780ee01e0020408b809b009201140148093025204500bf802a020605ec0b9809d⟩, ⟨0xd4d04601820a805181c00d2029,72,0x18002c8084001b01ec05040b00024016200c806c8018024204e805b000202f203540208022000e041c07b8020008400cc02d018101a001e8015010c021c044408900ef02ea05f00b4816b01380268090011f02ce03780928071011e03b80408117013604bc057807c01a205c406a017f01e0042407f0093025204500248045020605ec0b9809d⟩, ⟨0x6a681820a805181c00d2029,36,0x1a002800080a9003002b80270025029c050009d813c0304024c0228129020600a80718175013801f0068817100e2023c077017f02e603c00bd81140102045c04d809d⟩, ⟨0xdb36a681680a303501a408203701680a404e019,21,0x146007a00140068009015203340008099003001e001500f0022205a80b6009b00e2023c08a009d⟩, ⟨0x6f5b534129060021807003701a80c005a029,24,0x6000b8069005900fe039802d805e00c003ac0a48145028601940a0013f027c03bc04d807100d00210052809d⟩, ⟨0x10481b007803001700b404800c,4,0xfe00b80a20145⟩, ⟨0x35340a805181c00d2029,60,0x2c803640aa00e900c2018c0a401860012033002300010132061000c0026004e00940c28093020402100538068014a060c0978071015e023c092812000f803b806a00d102e205fc08f808102ce045c068007a0054044407780f002d405b008a017302ea05ec0be00de013605ac04e009d⟩, ⟨0x6f5f3740c005a026010c04101c00dc06a02d0148090040019,9,0x39007000fc02980590108016c09e814a⟩, ⟨0x1a9a05181c00d2029,29,0xbc02380318041818800f601a00528079008a023c049814a0236040008c8072023403b40c3809b00f403c008a017302ea05ec06f009d⟩, ⟨0x36179ba15003e41720a302080d4058029,22,0x2780e4006c017408000a6022e0318040808302d405b008a014a026e043c0880168006e02a003480f0⟩, ⟨0xd4de6e82000e806c03401800ad05182600fc070030017008203f01c00d405a008,32,0x10c03700118163021005e005b80220086015002a804700a000d8089811502d405b008a0116027a04dc0b4003700d203c00728110021e03140b7816d⟩, ⟨0x358fa12cdd04001e20d8068030014607e02e010407e03801a80b4032015,23,0x2240920153011405e002c00b700a80100023810d021c044c08a8137021e0440051013901d004580b78112⟩, ⟨0xcdd028c0e006902080d4052024,64,0x26403100b3017802bc05940b1016302c00358023018c012201dc037803c024a009408b8101020004080c5811f0262042c09c80e1017e031806280e801ca0298050808400b8016c0c5017a00d202a0068002a01e00448089811402e605d40bd817c01bc045803f0142028e052809b816f02da06240878110⟩, ⟨0x66e81b00c005181c00d203501680a4048018,66,0x9812d01be05dc082817400aa02dc0ad8151001c003c005816302c0047c00080a9019c03600b38018019604940128117012400a008081000204011002300d000f400a80890113022805cc0ba817b02f8037806d01160284053009b810f0220025c0b70170022a04bc036807d031a03c0037007e02de05b40c4809d⟩, ⟨0x6c2f47d9ba0e403601920b405181a406e0350148090032015,25,0xac023c005001200150030000002a000d007e00f803d002a01e001b8089817500fc050809b810f022000ac01b8095⟩, ⟨0xcdd030014607d03801a406c03501680a4048019,55,0x22409201230114005c0a9000002be003406c01250074009408b80fe024c0468081009201a000a8086810e02e605d40bd817c01b4050809b810f022000ac01b816b012e05b80b80115025e01b403e818d01e001b803f00850272039c08b016f02da0624089009d⟩, ⟨0x1b0bd1f66e81680a805181a406e03501680a4048019,14,0x40009015200040658018009c00940150175028404dc0878110⟩, ⟨0x37af9ba132026010c07d01c00dc06a02d0100064010005,10,0x88053017c0080008000d027a051c04280fe⟩, ⟨0xcdd03001680a303e81c00d203501680a4048020,68,0x174006407e00b3027004d805600db01ba0050076016102a005740ae0033020c05640ab815800a801540c7803f003e000c0000192020001d80c8812501a000a8089817b02f800ac01b809702dc05c0097807e0272039c08b0112012a06400c70176027a04dc087811000da01f40b7818d00dc05b40c4817502e60454078009d⟩, ⟨0x66e81800a303e81c00d203501680a4048020,31,0x2000480a90002032c00c004c004a04640c98190005405ec0a1018e02ec04f409b810f022001b403e816f031a01b80b6818902ea05cc08a80f0⟩, ⟨0x6c2f3740a805181a406e03501680a4048019,14,0x40009015200040658018009800940150175028404dc0878110⟩, ⟨0xd85e6e814607c03480dc06a02d0148090040019,37,0x14d015a053c00300b5000602e00668021007000ec01f804700ac014c03c81720200046403b019500f400a8078006e01c605cc0ba817b00fa04f40a38137021e044001580e4⟩, ⟨0x33740c005181c00d203501680a4048020,56,0x1aa03e00960133026a05980ad8156023e05880b1816002ce0360092811701fc04a8093011a020402480cb00a301c806500c7017601a004480b9817502f605f006f00da022c04f409b810f0220025c0b70170022a04bc036807d031a03c0037007e02de05b40c4809d⟩, ⟨0x19ba060028c0e006901a80b4052024,18,0x98018e00ce012c0cb806d021e03c00370110022605cc03e816f02da06240c6809d⟩, ⟨0x6b1f3cc25811687e03e810007c83a01c20d8068028c14009801a80a4040019,18,0x608139009004c80bb80c4019203d407d8112022a045809e813702de043c088015e⟩, ⟨0xcdd028c0e006901a80b4052024,73,0x1e016002d0096812e01e202e805b80fa01e600d004b00b90190031c0cc816602b605940b1016402c6058006b812f02d202600488092017a0654025012500f200d807f0117021404a4093810302360660068007a005403c0089011302dc05c008a816a02d804500b9817502f605f003f007d01b4045809e813702de05b40c4810f022005a001b809d⟩, ⟨0x3617a3ecdd07201b00d006482a414606901a80a4048020,30,0x4002f000602a80100038023a063c068002a00dc05d409e8137021e04400158119006c040001b80f002d405b008a0168012404680bd8173⟩, ⟨0x66e814607003480d4052024,70,0x50009e01000388028013501ca04e006981390148037406e011802cc05840a8815a02b205600cd808202d602f005d8130026201b404b8079006c047008d810000d4045c0630081010606680c680d000f403c0037010c021c04480b70170022a05a80b6011402e605ec0be00de022c04dc087811000fc01f40b7816d031205a001b809d⟩, ⟨0x33740a303801a406a029,5,0x117010201c8038819c⟩, ⟨0x36161f108003e41e20e807083601920ad05182800e0060,22,0x6a812b027204c807c00c402cc05dc061015e02b605940ab016202c6058008780f501f6044808b012f⟩, ⟨0x1b67d85e9004b01f00a004001f20f207883a01a00c005c82180e003c01a00a4044019,21,0x8c009a0228046808e00d604900808102027203f809100d801ba037006d0090023e059c06f009d⟩, ⟨0x1b0bcdd09603e210007c83c41d00e106c0324146070,7,0x678064810b0226047c0b380de⟩, ⟨0xdebebd35379bacc687201f20f106c032411e086030811806002600c8030010007,10,0x5d012e002c02cc00a001c01f400d00b8016d⟩, ⟨0x66e84b00d8064830014607003480a404a019,64,0x3a022c059812d025c02dc05d0051012c03f807900f101fe03d006401a1018e06800ad816402c6067c09780d000f400a80890113022805c008a817302ea05ec0be011600fc04f40a50137021e0440048019d00e000c4039811f02ce03780000012010200dc015806e0156032803a016f02da062402500f0⟩, ⟨0x337425806c030014607003480a404a019,60,0x2f001480a980c30262042c00d0094018a001005300ea020204980b5806400c60134036009800da0688068002a00dc044c0b70170022a05cc0ba817b02f801f803e813d029404dc08781100056067400900730102047c0b380de01c0033c0650074022c05bc0b6818902240128078009d⟩, ⟨0x19ba12c030014607003480a404a019,18,0x36817602f4068c02500f000dc04540b9817500fa04f409b816f02da06240878110⟩, ⟨0xcdd09601800a303801a4052025,46,0xb2015401ae0250031006900d80234047006b0202040801a8046034803c003700f501f6044808a017302ea05ec0be007e00fa036808b014a026e05bc0b68189021e04400b40037012006740398081023e059c06f009d⟩, ⟨0x66e84b00a303801a4052025,57,0xc8018e00d00d001640028035c0bb012f00060128036008d006c03f80850129024e040c0d280ab00000328009007000e8034001500f000dc0448089811502d405b008a017302ea05ec0be007e00fa036808b013d026e05bc0b68189021e04400b4002b006e02400ce8081⟩, ⟨0x19ba06483041500a303801a4052020,49,0x1e010e00d004400f90190031c04501a002c801d406b808d011c03f80850129024e040c0680112022604500bd817c01bc036808b0090033a00940d3011700540508097807e02ec04f409b816f021e04400b6818902ea05cc08a80f0⟩, ⟨0x6f5f6cf9ba0fc06e035810007c83c41d00d806b83001720ad054028c13004401b80a404e019,15,0x5d009c8055026800300058128000203f400c00950224044c0408117⟩, ⟨0x36179ba060028c0e406102080e005a020,8,0x14c017c0898116029404dc0878110⟩, ⟨0xd63e6e82000f907883a01920c005c82a014609803901c008803801a00a404e019,40,0x124049804b806b035206a005d0096018e05980aa8151034005880b2016001ae03f8037011202dc05c006d01160120020408f8167022e03780bb004a027a04dc0b7810f02200454078009d⟩, ⟨0xcdd03241500a303801a4052019,51,0x67c0cf00c5013e06a40be805f00d603fc08081aa034e05d802500d001e001b80890113022a04500b9817b02f8045809e814a033a020408f816701bc033805480cb00f000940d3011702ea00a80a10137021e0440097807e02de05b40c4809d⟩, ⟨0x66e81920a805181c00d2029,45,0x1a9018e019c03581a00206041008080d7006a01180d580d001e001b807a80fb022405cc0bd817c00fc036808b0168006e02400ce8081019c032c03c0025034c045c0ba802a028404dc087816f02da0624088009d⟩, ⟨0x33740a805181c00d2029,55,0x15002c800c001605f800080c5003006a401b009200cc01b40808126024e01b004c01ac015203380658078004a0698040811701a000a8078006e022605b80b8011502d405b008a017302ea05ec0be007e00fa050809b816f02da0624087811002d000dc0ce809d⟩]
def os : List (Nat × Nat) := [(385,0x1a9a08c03041500a303801a405201e), (386,0xd4d04601820a805181c00d2029), (387,0x6a681820a805181c00d2029), (388,0xdb36a681680a303501a408203701680a404e019), (389,0x6f5b534129060021807003701a80c005a029), (390,0x10481b007803001700b404800c), (391,0x35340a805181c00d2029), (392,0x6f5f3740c005a026010c04101c00dc06a02d0148090040019), (393,0x1a9a05181c00d2029), (394,0x36179ba15003e41720a302080d4058029), (395,0xd4de6e82000e806c03401800ad05182600fc070030017008203f01c00d405a008), (396,0x358fa12cdd04001e20d8068030014607e02e010407e03801a80b4032015), (397,0xcdd028c0e006902080d4052024), (398,0x66e81b00c005181c00d203501680a4048018), (399,0x6c2f47d9ba0e403601920b405181a406e0350148090032015), (400,0xcdd030014607d03801a406c03501680a4048019), (401,0x1b0bd1f66e81680a805181a406e03501680a4048019), (402,0x37af9ba132026010c07d01c00dc06a02d0100064010005), (403,0xcdd03001680a303e81c00d203501680a4048020), (404,0x66e81800a303e81c00d203501680a4048020), (405,0x6c2f3740a805181a406e03501680a4048019), (406,0xd85e6e814607c03480dc06a02d0148090040019), (407,0x33740c005181c00d203501680a4048020), (408,0x19ba060028c0e006901a80b4052024), (409,0x6b1f3cc25811687e03e810007c83a01c20d8068028c14009801a80a4040019), (410,0xcdd028c0e006901a80b4052024), (411,0x3617a3ecdd07201b00d006482a414606901a80a4048020), (412,0x66e814607003480d4052024), (413,0x33740a303801a406a029), (414,0x36161f108003e41e20e807083601920ad05182800e0060), (415,0x1b67d85e9004b01f00a004001f20f207883a01a00c005c82180e003c01a00a4044019), (416,0x1b0bcdd09603e210007c83c41d00e106c0324146070), (417,0xdebebd35379bacc687201f20f106c032411e086030811806002600c8030010007), (418,0x66e84b00d8064830014607003480a404a019), (419,0x337425806c030014607003480a404a019), (420,0x19ba12c030014607003480a404a019), (421,0xcdd09601800a303801a4052025), (422,0x66e84b00a303801a4052025), (423,0x19ba06483041500a303801a4052020), (424,0x6f5f6cf9ba0fc06e035810007c83c41d00d806b83001720ad054028c13004401b80a404e019), (425,0x36179ba060028c0e406102080e005a020), (426,0xd63e6e82000f907883a01920c005c82a014609803901c008803801a00a404e019), (427,0xcdd03241500a303801a4052019), (428,0x66e81920a805181c00d2029), (429,0x33740a805181c00d2029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 385 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1a78d3066c3331988c6062c3141898c3061630a16d0aa852e291146098449a24112008543821bf0dd06d43561a80c206082e816d0b505942b61480a184ec25611a08c84382080fb05602040e607203581a00ca064030017c0aa04f01a00c404e018006802c014001 else (if page<2 then 0x3fe9f9cf687ae3b01d6ceac6e93719b64d926b23531a80d2e69434099b0c9c64332098a8c3a6123081830b945c92e41714b765b02d716a8b4c5a22d09678b1a5892ad9510a6a528291142098a4b8259129c93448824112008f846722991388863d11ce0e4c6ec354 else 0x704381dbfcdf16f5b741b8edc16dd36ddb6cd7b69232ed960cae5faafad7ccbdc5ecaf0977cb885c1ad51672af1577ab2d594ab6555aaa1544a9f54f2a5d4e6a5d52728293e49e94ee276d3b29a24d0a6792768f947aa3c91da8bb45aa2a50a6852420a0f5060820)) else (if page<5 then (if page<4 then 0x999cc9e63d2f6945c9f24f524591b487642f1fc8f9c7ae3cd174880c3b61d90d1858c2c215f0ad855c29e14309e84e41ca0e305f82e40e204702280a3ff5feeff67f7bf95f8cfb47ccbe5df22f777ac3cbde50f267863c21dd8edb74eba4dd12e83733b941c9ce43 else 0xb555aa6d39699b4bda22cf3672b1b5872c1d60bb0157dabd55b4ad7563eae9542a9fd412a074f5a77539a9c94caa6152de9634a2a50d20a8ff47aa3c51ca8d7464a304ffe7fd3fd9fdcfea7f13f79fb4fa27c53e19e64f0276b3889bf4dd26af3549a9cd3e699344) else (if page<6 then 0xcaae54f297945ca0648f1cf8dbc6d633b18d89fc49e2030ed86bc3561a70d1865c32618f0c585cc28e10b069832c18e0c305f82ec16e066fff7f4befdf7afbb7dcbeddf42f7d7a9bd45e92f3f77cbb05d1ae5d710b795bc2ddb6ebb685b3ad6f6b1b585abed5b6ac else 0x1956))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 50, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 370) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg370 : ∀ k : Fin 3, 6264 ≤ seedRef (370+k.val) ∧ seedRef (370+k.val) < 6320 ∧ seedMask (370+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (370+k.val)-6264) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 370 ≤ i) (hi : i < 373) : 6264 ≤ seedRef (i) ∧ seedRef (i) < 6320 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6264) := by
  have h := origin1Pg370 ⟨i-370,by omega⟩
  rw [show 370+(i-370)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6264 ≤ i) (hi : i < 6320) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6264) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 6264+(i-6264)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6264) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg373 : ∀ k : Fin 5, 6320 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 6379 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (373+k.val)-6320) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 378) : 6320 ≤ seedRef (i) ∧ seedRef (i) < 6379 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6320) := by
  have h := origin2Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6320 ≤ i) (hi : i < 6379) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6320) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6320+(i-6320)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6320) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg378 : ∀ k : Fin 1, 6379 ≤ seedRef (378+k.val) ∧ seedRef (378+k.val) < 6440 ∧ seedMask (378+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (378+k.val)-6379) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 378 ≤ i) (hi : i < 379) : 6379 ≤ seedRef (i) ∧ seedRef (i) < 6440 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6379) := by
  have h := origin3Pg378 ⟨i-378,by omega⟩
  rw [show 378+(i-378)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6379 ≤ i) (hi : i < 6440) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6379) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6379+(i-6379)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6379) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg379 : ∀ k : Fin 6, 6440 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 6487 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (379+k.val)-6440) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 385) : 6440 ≤ seedRef (i) ∧ seedRef (i) < 6487 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6440) := by
  have h := origin4Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6440 ≤ i) (hi : i < 6487) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6440) := by
  simpa only [show 6440+(i-6440)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6440) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6487, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs373 : i < 373
  · by_cases hs370 : i < 370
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
  · by_cases hs378 : i < 378
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs379 : i < 379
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
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<45) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<45) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State5]
  by_cases h : i<6487
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6487 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6487) hj
    change Sat f (wantedMask (i-6487))
    rw [q]
    exact outGood f good _ hj
