import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0xa3009002800c004, 0x6e02200c805c014004, 0x82408802400a0030010005, 0x42a0cc036014009a0440120074010005, 0x2e00f006602040e206c03501a00cc065028013409204401d0088018005, 0x13401a005, 0x37ae04401680a4028005, 0x37260fe07e030008203c01c0074032005, 0x6f5c0ca05501680a4032005, 0x150019404a005, 0x4a015003801680a404c005, 0x26812408a005, 0xd6305201c20d1034019c092005, 0x10c821808c02600b0038010007, 0x13c01e007, 0x3380dc04e007, 0x34801c008003041780a204c810004e007, 0x27812408e007, 0xd6305381c20d10370178092007, 0x53819c07f038815c09e007, 0x331c12805401a007002d014805c014008, 0xdeb813c09a030010007c018008, 0x1bd712c09200a004d014808001c008, 0x5c419c06e027813408c045018008001c008, 0x8c02600b005700f8064028008, 0x19ba08c02600aa038010006402c008, 0x337411804c02180b005701c0080032008, 0xdebe8533ce2a013209604900c105f82dc14406102600a4040008, 0x5200d00500248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5200d006502b8134092008, 0x198e0248048014009, 0x66e8032009, 0xdeb82a40c2009, 0x33d19ba054028810c009, 0x1f1061028810c00b, 0x1d600b, 0x37ac00b, 0x33010207d03601a00ca050026811004800c, 0xa603300d805c028013408800c, 0x1ac8d4d853019c0cc036017008800c, 0x1bd6106828c0e2055027813409200c, 0x684b3741ac060828c09a00d, 0x33409a00d, 0x3591a9b12c03841a200d, 0xa703380dc050027812808c00e, 0xa703380dc05e028013c08c00e, 0x11e00f, 0x33d198e04c0218030012, 0x1d6013, 0x3374013, 0x37ae07d03080b403a014, 0x2a80d4032015, 0x66e823009802a80e0032015, 0x2e81640aa015, 0x12a015, 0x1b807c032017, 0xfc03e017, 0x2f81640ae017, 0x8540c00400108078038018, 0x6e4f48022107e03ac1c80c205d02e016e0a104c82000fa06102c810403a018, 0x6a701840a204c0218074018, 0x5600f006002c81580a8018, 0xdeb026010c018, 0xcc036017009904b0250110018, 0x4b00ff07c83601820b70530264110018, 0xcdd0384142018, 0x492018, 0x6f5c0aa04d02080b403a019, 0xcdd046013005502480e0040019, 0xcdd0218042019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x2080e406a019, 0xcdd046013008602c010406a019, 0x2080e406e019, 0x66e82300980308154070019, 0x25c1240180072019, 0x25c1240380072019, 0x2c8154092019, 0x3c8164092019, 0x3081640aa019, 0x3c81640aa019, 0x358e0eb06b03500b2019, 0x35e9ac706b03500b2019, 0xcdd021803c01c, 0x2b807c03001740a801c, 0xf404201d, 0x37ae06102a80d405a01d, 0x2080f405a01d, 0x2080f406a01d, 0x1240500180080030010407001d, 0x4900c0030010407a01d, 0x2bc07e030017c0ac01e, 0xcdd663413c01e, 0x17c04201f, 0x3f810407e01f, 0x17c07e01f, 0x96028008002080f006e020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0xcdd046013008602c0154070020, 0x50018008002080f8078020, 0xb0038010006102f01540a0020, 0xb003800c205e02e01600a0020, 0xcdd0218082021, 0xcdd02180c2021, 0x142021, 0xcdd83ac074022, 0x442023, 0x36cc023, 0x37ac023, 0x8240e806c0340194088024, 0x3280d4052025, 0x8140ec06e034019c08c026, 0x8340ec06e034019c08c026, 0x8500ec06e034019c08c026, 0x3380dc052027, 0xcdd05200d00670268124052027, 0x14e027, 0x36cc0c205d02a010c028, 0xd403e41d00e105a82a4142028, 0x6798150028, 0x4b2028, 0xa0030010006102080d405a029, 0xdeb6c2c2500a803400e005a029, 0x2080e406e029, 0x66e84b80a104c8104072029, 0x1bd6d8581c40d2029, 0xd0a679c15802c, 0x684815802c, 0x4ba02c, 0x50018007d030810407002d, 0x1bd6d1f85001840c0043020007002d, 0x3e810407a02d, 0x19ba0a0030010c07f030817c08202d, 0x1ac8d4d853019806502e014008802d, 0xb803c00e2068033813c09a02d, 0x34241ae077028c11c02e, 0x4520f007303381820af055029811c02e, 0x1a9a06102e815c02e, 0xd0a679c15c02e, 0x5c01e007103601a009e02f, 0xb803c0100071034019409a030, 0xb803c00fa071034019c09e030, 0x21407803440fc071034019c09e030, 0x82031, 0xa800e2031, 0x1b66d2002d010c034, 0xd4d6900168034, 0x4ca034, 0x1bd6d2002d810c036, 0xd20684c16c036, 0x50018007f0308104070037, 0x3b819c0ae037, 0x1b930a003f81f80c00308104078038, 0x4081e4082039, 0x172039, 0x6d981840c005d021808003a, 0xd85e8fc1d20ba05481e009003a, 0x1b66cf403a810c07103501a409203a, 0xdb367a01d408603501980c803a, 0x1b66d63ea6810c03a, 0xd4e690417403a, 0xd20e8fc1d603a, 0x6f5810c03b, 0xd8583e419203b, 0x6e4c1d603b, 0x34299e712404b015806c030013408003c, 0x2000e806082d415a0a90530280110040, 0x8003781820b704f826411c040, 0x7002000c105e02dc140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0xfd07a03b01c20d506082e015a040, 0x13207002000c105f02e016a040, 0x37adb9315005c00e206e034019c0a0041, 0x4081f40c2041, 0x4081fc0c2041, 0x1b9307582040e2041, 0x1bd6dc982040e2041, 0x37ad9ba05c826010c041, 0x304142041, 0x2a8134092045, 0x328134092045, 0x368134096045, 0x18a045, 0x33813c092047, 0x6d9b5380c806102e810c048, 0xdeb032010c048, 0x3081640aa049, 0x3c81640ae049, 0xe603b01b80d0066832811804c, 0xd646a6c19804c, 0x6b1819804c, 0x1840a204d, 0x3081740aa04d, 0x3881b40ca04d, 0xa804b017003881b80d004d, 0x7883b81d00d8067832418c0ad04702200e004e, 0xdeb033810c04e, 0x1ac8d4d87381dc0de068032811c04e, 0xd646a6c19c04e, 0x1840a204f, 0x5c01e008003881a00ce04f, 0x3881bc0ce04f, 0x5c01e007103701b00d0050, 0x5c01e007f03881b00d0050, 0x5c01e008003881b80d0050, 0xdeb6c2c2e00f004001b80d0050, 0x1c40c2051, 0x1a2051, 0xd7a6b1c1a8054, 0x3081640ae055, 0x3c81840b2055, 0xd7a6b1c1ac056, 0x510218100058, 0x1b2059, 0x1f40ea05d, 0x2040fa05d, 0x1fc0ee05f, 0x1be05f, 0x1bd607002e810c060, 0x7803b810007e03841bc0d806a0280138060, 0x2a012e03e4172060, 0xdb36c2c1c0060, 0x37260fe07e02040e2061, 0x37260fe07e02040f2061, 0x1bd7cdd08c41c00d0061028011c061, 0x9601c2061, 0x9741c2061, 0x1b6605181a80cc064, 0x1b66d8581a80cc064, 0x1b0b07f03f00cc064, 0x6d9b6160fd07a83540d4064, 0xd9c6c2c1c8064, 0xce065, 0x3e81e40ea065, 0x36cdb3707503980d4066, 0x3f81e40ee067, 0x1d2069, 0x1b6407503981c806a, 0x6d901e606a, 0x37ac06b, 0x1da06d, 0x1de06f, 0x6e4f58e0e905482180f0070, 0x6e4c1fc0fc07b03d01e20ee07083240f0070, 0x1bd607903c010c070, 0x46010007f03f01e40f107402e8160070, 0x7c02000f107583a0160070, 0x2000f907a03c41d80e806c0340170070, 0x1a907f03f01e40f10740340174070, 0x1b0b07c83a4192070, 0x7c01f20f107703b01a0070, 0x1b0b07803981c8070, 0xdeb6d941e0070, 0x542070, 0x1bd6dc983e0102071, 0x2040fa075, 0x2040fe077, 0x1b9307f03f01f0078, 0xde06e4c1f0078, 0x1f2079, 0x1b0b07303900fc07c, 0xdc983ac0fc07c, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0xfe07d, 0xdeb6e4c1fc07e, 0x202081, 0x8b41b00d006102e01600a20500264110086, 0x231061028813a086, 0xd4d0308144086, 0x6798144086, 0x6e48184086, 0x38c0e606b033818e086, 0x6a681d6086, 0x8c41a00b00500238118088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x11a089, 0x11e089, 0x324132089, 0x142089, 0x1a2089, 0xd603b01820b505682a815208c, 0x14208d, 0x33415a08d, 0x14208f, 0x6f833c18e08f, 0x1a208f, 0x6b82dc132097, 0x492098, 0x304142099, 0x384142099, 0x7c82e4152099, 0x7c82e416a099, 0x7083641aa099, 0x3b80fc07003741a809c, 0x1620a1, 0x3841820a1, 0x1a20a1, 0x8083841ba0a1, 0x14e0a3, 0x1560a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x6f5b47e0a3, 0x6d9b6160a3, 0x7282b41520a5, 0x7382bc1520a7, 0x4b20a8, 0x7c82e416e0a9, 0x7c83041720a9, 0x7201d00e106b833c1920a9, 0x1d60ab, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7e830417a0ad, 0x7e83b41ca0ad, 0x6082fc16e0af, 0x7f830417e0af, 0x1a20b1, 0x3e80fc07a83901a80b4, 0x7c83041720b5, 0x7e02000f907b03a01b00b5, 0x3ec0fe07b83981ac0b6, 0x7c83dc1ae0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x7e02000f907b03d01d00b8, 0x1d60bb, 0x37ac0bb, 0x8c02000fd07a03b01b80bc, 0x26412e09201c00c0, 0x37adb6508083c81c20c1, 0x1bd6d8584041c20c1, 0x3900e806c032418c0c4, 0x1c407203501980c5, 0x6b833c1920c7, 0x7b837c1ae0c7, 0x3841a20c9, 0x3c41a20c9, 0x7c83c41d20c9, 0x1d60cb, 0x3841a20cd, 0x3841a20cf, 0x3c41c20d1, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x7c83dc1b20d7, 0x1d60e5, 0x1d60e7, 0x36cdb0b12e03e41d40e9, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1fa0eb, 0x1fe0eb, 0x35ea0eb, 0x36ce0eb, 0x6f5b7260eb, 0x5420f0, 0x37ae119, 0x41a129, 0x37ae129, 0x43212d, 0x418141, 0x37ae141, 0x410149, 0x41a149, 0x42a149, 0x41214d, 0x40a14f, 0x41814f, 0x41a159, 0x41215d, 0x40a15f, 0x37ae161, 0x408171, 0x410171, 0x418171, 0x428171, 0x430171, 0x440199, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4621ad, 0x4401af, 0x4461c1, 0x4501c1, 0x4621c1, 0x4421c5, 0x43a1c7, 0x45a1c9, 0x4421cd, 0x43a1cf, 0x4421dd, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x337598f, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x37ada41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x37adaf5, 0x366db0b, 0x6f5b727b39, 0x37adb67, 0x37adbc1, 0x1bd7cdd01840be04f01780b4040008, 0xc3, 0x1bd60a4028c10c06802c014009a049, 0xdeb6e4c1f20e106883041780ad051818008002c, 0xdeb6b181a20860300134032005]
def ts : List Step := [⟨0x1bd60b80344146086038819c0c004d,32,0x29006e8051010f010c041805c0094011a03400db00cc02c802900d501ac035a03040af8173022e02a40da80f7012e05d00b280e202ac06ac09e01b8⟩, ⟨0xdeb05c01a20a304301c40c004d,63,0x1d404c807e005005380a1002c0162063c0c98191011e052c04700a20120043808880f9020c02e0089009201a6034804980c9017803ac0de01a801ae04a009981630198059005201aa035806b4060815f02e6045c05480f7012e05d00b280e202ac04d409b0138035206ac09e01ae036004f40da81b8⟩, ⟨0xdeb034414608603881940c004d,53,0x5a01e2001003a0040005600a400501bb000c0000009001d0040032405e007302c605d00b280cc02c800840138034034e06a00d8013d031006040bf0182030c06e40be0187037a02900d501ac035a05cc08b80a9036a03dc060815f01c4055806b81b8⟩, ⟨0x6f581a20a304301c40c004d,64,0xc2038004f00760020026c057015900820288031004800da018c07080180026003c000801d001a034405f80a5037c060c0bf817c030a061c0de81b001ea04f409d813a027004dc06b81280198059001080270068069c0d400a4035406b00d680c102be05cc08b80a9036a03dc04b817402ca03880ab01b8⟩, ⟨0xdeb08341a2086038819c0c005902b013408a018,79,0x6500ab801101dc05980a4814800ee043c05600f30220016c030803d02b402f403180a2005e00c0036818302fe05e000c0188030a062406a0106021601000c081b601ae00840d380a4035406b00d68173015206d407b809702e8059408b00bf01a203bc07801b4022e06c006c00bb035c04540df81b2001e000000600c102be009c01a01a800e603300b200e202ac011402081b8⟩, ⟨0x10603c019c07103701a00a004f026811808a00e,5,0xbd01a400bc0c38180⟩, ⟨0x37ac17007c83541a2086038819c0c004d,42,0x5900e4014403e00878085010e02d00690094011a06d806b80a4035406b00d680c102be05cc05481b501ee025c0ba0165022c0344066016401c405580b380ef01e006d008b81b0035c04540df81b8⟩, ⟨0x1bd606882180e2067030013408a018,65,0x43013601fc008007a00f60038088803c01440050018006d02fe00600c281890384042806181c0025e01040db0122012e05d006c00bb035c04540df81b2003e05f00e0800f0000003003980d102ca00840138034034e06a005f80cc02c8035c05201aa035806b40b98117015206d407b80c102be03880ab01b8⟩, ⟨0xdeb034410c071033818009a045,47,0x708085001800a801200e1801f02f8070400780d8000002ec00601b600e606c806b8021004e00d00d381a8014806a80d601ad02e6045c05481b501ee025c0ba0165035c04540df80bf0182057c06880cc02c803880ab01b8⟩, ⟨0x6f581a2086038819c0c004d,67,0x6480c600b0023601ec09f014802d6039003c01400144043c0428087020c044808400ca0168025004680d5012a06200be801d038803bc06880bf01e006d80da00d7024404cc0a600cc02c800840138034034e06a005201aa035806b4060815f02e6045c05481b501ee025c0ba016501c4055808b01b0035c04540df81b8⟩, ⟨0x37ada9bcf388242000f907383841a20af04301d00d80680328170088040,32,0x13002b409f807502d6050003f8085010e00b8046002a00e805f80b98117035806b40d881b201ae0488099816402c606c00d700a2036a02a40ab01b8⟩, ⟨0x37ada9bcf385c01c20d104301c40cc04d,49,0x5000c0000009001d02f6071808380df0122043808300b802240248069809300e6035c0b180cc02c800840138034034e06a005201aa035806b4054809702e8059407901b302e6045c05e00c102be032407601b0035c06d407b81b8⟩, ⟨0x37ac0d104301c40c004d,55,0x16806f0038000801d00148003001400180000012003a00780c1017e02f806200c30187038e032405e00ec038a06c00d70116022a06fc05201b500e603dc0548173022e06a80d601ad01ae058c0ba01650198059001080c102be03880ab00270068069c0d401b8⟩, ⟨0xdeb03c010c070,4,0x1ec041007e00f7⟩, ⟨0xdeb034410c060,13,0xa6018a03180e401c902c605940da80a9036206c80710156⟩, ⟨0xdeb033010c04c,7,0x29806280c6036a02a40d881b2⟩, ⟨0x1bd607c82e416a086,9,0xb9014404b80a701b502ac06a005481b8⟩, ⟨0x37adb0b06002a010c07101e00b4040019,14,0xbb01790102019c042004b00f802e008b80a2036a02a40ab01b8⟩, ⟨0x1bd6d85e8fc1800a804301c407002d,13,0x17602f2020404480840170045c05100a900f806d40ab01b8⟩, ⟨0x3901c407403901b00d4068032415a08d,4,0x2b80470092811e⟩, ⟨0x37af9ba12e896046222d0ee07303880fc07603a01c80d806a03401940c905c02c01440a00430184052008,18,0x638017018804a80ae01130238047c018813001d003a803701cf032e051408a01b8⟩, ⟨0x1f107b83a01cc0df06c03401920b00500230110086,10,0x8c015e024e047408d01a0032c06700cb819f⟩, ⟨0x1ac7cdd07c42000f707583581a80b5056828013008601d00a4032008,22,0xa380af0144012c00d805702a0036c0d1019c032806800b8016a02aa05c80b8817502e6045c02401b8⟩, ⟨0x25d11087c42000fc07c83c41d60e406c03501920b80540288140086,67,0x8003801a006e02f8025015b013805780a881d2009000c809001d101c603940e80198033400940cd8114034005a80b60162006603600b8817502e6045c0d38153029a05480d1819e0342021c0a301cf028a06540cb819f02c205800a0007c02e4055401201aa035802a00d581a9022c01c003880aa036006b808a81b8⟩, ⟨0x19e8cdd04a02300a804c02180aa03701680a404c0220100048014008,6,0x1000b0034012801901a7⟩, ⟨0x3ac14209904300dc05a029,20,0x2180274044008201440394095812c02d205a80aa8172015605e80b98117036006b808c81b8⟩, ⟨0x3ac1500a1043015406e02d,37,0x901da000803c801a0094075001901d502e005bc013003302ee05d40b981b0035c04640d3806f00f8009009c81aa0358029c0d781b102e2055403800ab022e01c80b901b8⟩, ⟨0x36cdb0b12e09601fc0fc051028410c055,12,0x1b8039802a80e5025804a80228105034a069808b81b8⟩, ⟨0x1b0b0a003981c80c005102180c205502080b4052019,6,0x5b010c01b8022002a804b⟩, ⟨0x1b9307582040c2041,3,0x43405a80b6⟩, ⟨0x1ac8d4d83e41dc0e607203601ae0c905682840c2051,11,0x57406580ce0202040c06780d6036006b80908126⟩, ⟨0x1d60a8050826410c055,65,0x420072062801a803e00b20194035008a021a022c03581da025204b808480c001b6026006d00c201b2037404000dc03b2076005100e5025604b00b4816a02da05e80c2017300e001c8090806f00f8051404e01d6010e075c0a001b0035c04640b9016f02e0029c0d781b102e2055405581170352045809c81b8⟩, ⟨0x1bd7db36b235379ba12c03f81f80ee07603981c80ca05d02dc1440a104c02180c205501d00a4032008,47,0x33407081b700d8024406400c7029400700598194033206800ce010202060414073011201300268051010901b80124025804c0142015402800ea022e04580ba81840358029c0d7813300de049804381d7036006b809501b8⟩, ⟨0x1b93d8583d81d60e807083601a80c905802040f0041,17,0x14f029a068c0d0819e033a03ec07f0103016e04480b4816a02da04240b78170⟩, ⟨0xeb06a02a0142086,67,0xec02c806800be07740a880f402120054060005600b0037400d004700d2012c051013201ca0770019012a03b602700eb008703ae009003e014002d205c00b5016c02da05880b78026006605dc0ba817a02e606a408b0139036003600d70119034e01c00390172035406b005381af036205c40aa80ab022e01bc09881b8⟩, ⟨0x19ba0a0046018009804302000c005502080e0040019,7,0xec02c806800be0068011012a⟩, ⟨0x1a907583841a80b705082180b202d,61,0x4600b2005801680c4026803380ae0153028604700d20197033006540c7018d031605a40b6016202e604cc090806f0248008804b00a20264037406001af0362028c0aa8053035606a408b0139036005040ef015100b0042402b004400e002ac039017201b006b808c8171022e05bc0b801b8⟩, ⟨0x3ac1a80a104301800b2039,41,0x9c03c0013c03e804b010e02600268051014e06bc0d880a2026404a8096010902de05c0051805602aa077802980d802e20110072807000e405c80558117035606a408b0139036006b808c81b8⟩, ⟨0x1d60d405082180c0059,53,0x800c0016401d0002013805440ee81df0034078405181090180015802c005301ba05c00b7802602ea05e80b980d8035606a408b0139014e06bc0d8817100de04c40ef00a202640554011004400e002ac08b8072025404b00728172036006b808c81b8⟩, ⟨0xeb06a028410c060,44,0x20001f408480fa0206012c0500098016e01a402700dc03c402880960044026403940b48170027205a80b7016f02ea05cc038007202e406c006c01ae0232029c0d781b102e205540558117026601bc0ef01b8⟩, ⟨0x36cd9ba08c03841740a104301840aa03a,9,0x4b00a0028803f812c008804c807481b8⟩, ⟨0xeb05c028410c06102a8104072029,59,0x10801c818a006a00f802c806500d40228086808b00d604a40ed009c028a021c041008302d205a80b6817a030806a408b00a7024201bc0f2007000e405d40b980ba01ba00fc02a80ab01b603640d70119018003080d781b102e205540b9010901b403700ec8139022e05bc0b801b8⟩, ⟨0x12c03ac1700a104301840aa041,60,0x8400e40c50035007c01640948065013801a8033008a021a022c03581da028a021c0eb816902d405b40bd0184035204580d800a7024201bc0f2007000e405d40b980ba01ba00fc02a80ab01b603640d70119018003080d781b102e205540b9010901b403700ec8139022e05bc0b801b8⟩, ⟨0x4900e0060010407a01d,5,0x1580134021c02f005d⟩, ⟨0x3ac1520a104301840aa041,55,0x2140ed008a00d60434032806400b2079c034009f03ca01fc0f3012d0212030006d803f008a036806100d900aa037406e01d9017405a40b8016a02da05bc08b0139035c04640bd01840358029c0d781b102e201bc0f2007000e405d40b980ab022e05c80aa81b8⟩, ⟨0x758350142086,73,0xdb003205a002c815401fe00d802e014d0130048c0d181a1032006780ce80fd0204042407d010301ce03980890145010e037002900a100aa0140019012a025602880f401e40046078c0ef0131024804cc0b48170027205a80b7016c02da05100b7803302ea05cc0d800d8035c04640d3807000e405c80d501ac014e06bc0d8817102aa02ac08b81b8⟩]
def os : List (Nat × Nat) := [(444,0x1bd60b80344146086038819c0c004d), (445,0xdeb05c01a20a304301c40c004d), (446,0xdeb034414608603881940c004d), (447,0x6f581a20a304301c40c004d), (448,0xdeb08341a2086038819c0c005902b013408a018), (449,0x10603c019c07103701a00a004f026811808a00e), (450,0x37ac17007c83541a2086038819c0c004d), (451,0x1bd606882180e2067030013408a018), (452,0xdeb034410c071033818009a045), (453,0x6f581a2086038819c0c004d), (454,0x37ada9bcf388242000f907383841a20af04301d00d80680328170088040), (455,0x37ada9bcf385c01c20d104301c40cc04d), (456,0x37ac0d104301c40c004d), (457,0xdeb03c010c070), (458,0xdeb034410c060), (459,0xdeb033010c04c), (460,0x1bd607c82e416a086), (461,0x37adb0b06002a010c07101e00b4040019), (462,0x1bd6d85e8fc1800a804301c407002d), (463,0x3901c407403901b00d4068032415a08d), (464,0x37af9ba12e896046222d0ee07303880fc07603a01c80d806a03401940c905c02c01440a00430184052008), (465,0x1f107b83a01cc0df06c03401920b00500230110086), (466,0x1ac7cdd07c42000f707583581a80b5056828013008601d00a4032008), (467,0x25d11087c42000fc07c83c41d60e406c03501920b80540288140086), (468,0x19e8cdd04a02300a804c02180aa03701680a404c0220100048014008), (469,0x3ac14209904300dc05a029), (470,0x3ac1500a1043015406e02d), (471,0x36cdb0b12e09601fc0fc051028410c055), (472,0x1b0b0a003981c80c005102180c205502080b4052019), (473,0x1b9307582040c2041), (474,0x1ac8d4d83e41dc0e607203601ae0c905682840c2051), (475,0x1d60a8050826410c055), (476,0x1bd7db36b235379ba12c03f81f80ee07603981c80ca05d02dc1440a104c02180c205501d00a4032008), (477,0x1b93d8583d81d60e807083601a80c905802040f0041), (478,0xeb06a02a0142086), (479,0x19ba0a0046018009804302000c005502080e0040019), (480,0x1a907583841a80b705082180b202d), (481,0x3ac1a80a104301800b2039), (482,0x1d60d405082180c0059), (483,0xeb06a028410c060), (484,0x36cd9ba08c03841740a104301840aa03a), (485,0xeb05c028410c06102a8104072029), (486,0x12c03ac1700a104301840aa041), (487,0x4900e0060010407a01d), (488,0x3ac1520a104301840aa041), (489,0x758350142086)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 444 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2a994c8a5e52828c942c9d64e4262130c92047d23d11bc8da42d21610108003fe1eb0f5479c3c41ca8e4071636a1b18d3468a32818e0c5461c2ce1618ad454a29c14c8a084d425f12e8950490247115886c3961a409f04f01c40ca053025010e05801c0058004001 else (if page<2 then 0x4aca55128a911468a2d515e8a845322910f4866426212908681e3ff9fdcfc87ba3dc1e94f3c7963c91e28eb87583a49d04e7c70e3851c14e006fe37b9bb8dae6ba35c9ab8d5a6a034e19f8ce866732f9954ca663631a18c4c5a61e30897c4bd85e92e396e4b0656e else 0x7883c25de6eeb7753b29d90eb67593a6dd34e8a739b9bdcc4e6172db8e1c68ddb6e4370db54d5c6ad3551a58d1468633c99daccd64d32098e6c6e634b0a9852bd55d2ae7571eb8e5c62db96b4b5859e2ce95a6aca5632b05566aac5492a39518a184d7a6692ce95e)) else (if page<5 then (if page<4 then 0x9c64e126ef334997ccaa645319988cbee5f12f296acaf25632a4950ca5a52727c93b49ca4e325c925491645d2178f0c71a3371998c7c63a3071658a844fa27113588ac3ce19f0ce865c32a14d0a584d425a10706082c40ba04f02380fc052024fe17aa3d3de70f37 else 0xbefdedaf35797bcb5e56f27792bc8de0eeef762bad5d56e936fbb74db46d8d6b2b58da7ece75faafad7b2b7d5b6ad1d606ae9573ab555a6ac555caa2548690947fa3dd1c28dd467a20d0f686d431a17d0ba855428a10d07a8373fe9fccf3a78b3c29dc4ece73b392) else (if page<6 then 0xd656b13575ab8d5beaa754ba74d3469934aba2ed14689f44ba24d11e88b443a20d0b683b40d9d8ce8673f3759acccee65b31997ecbee5b32b7948c99643f215904c78e3a31bf8c0c5e62eb147896c4862270f986fc30617b0a584ac2160ff07d838c0fe04b0157f8 else 0xfc67e2ff13f64e49f107881c3ee1d70e7869c33e1970c7861c2ee16f0b3857c29e12f043815c03e00efe37e7bf1df86fbf7dbbecdec6f27757ba6dceee4f71db8cdc56e276c3b5fdaded4f6a5b50da7ecf7627b12d886c3f61dafbd77ebab5cbacb))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 7234 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 55, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 7234 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 439) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg439 : ∀ k : Fin 1, 7282 ≤ seedRef (439+k.val) ∧ seedRef (439+k.val) < 7327 ∧ seedMask (439+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (439+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 439 ≤ i) (hi : i < 440) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg439 ⟨i-439,by omega⟩
  rw [show 439+(i-439)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Pg440 : ∀ k : Fin 4, 8003 ≤ seedRef (440+k.val) ∧ seedRef (440+k.val) < 8077 ∧ seedMask (440+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh19) (seedRef (440+k.val)-8003) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Eq (i : Nat) (hl : 440 ≤ i) (hi : i < 444) : 8003 ≤ seedRef (i) ∧ seedRef (i) < 8077 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh19) (seedRef (i)-8003) := by
  have h := origin19Pg440 ⟨i-440,by omega⟩
  rw [show 440+(i-440)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Lift (i : Nat) (hl : 8003 ≤ i) (hi : i < 8077) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State19) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh19) (i-8003) := by
  simpa only [show 8003+(i-8003)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt19 (i-8003) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<8077, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State19) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs439 : i < 439
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs440 : i < 440
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh20) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh20]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State20]
  by_cases h : i<8077
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-8077 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-8077) hj
    change Sat f (wantedMask (i-8077))
    rw [q]
    exact outGood f good _ hj
