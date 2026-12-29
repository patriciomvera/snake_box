import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0x13401a006, 0x1a80a404a006, 0x2a812408a006, 0x29006802c0134092006, 0x6f5c08c02600b0038010007, 0xdeb826010c04d023009801a007, 0x5c01e007, 0xf806402e007, 0x1b806402e007, 0x2b806402e007, 0x11c02e007, 0x37ae08103f807c032007, 0x3380a404e007, 0x1bd704081fc0ec06803380e006e007, 0x33812408e007, 0x6f5c0a00300100038018008, 0x32009, 0x6f5c0b803c010007402800c, 0x37ae055028013c088030012008003200c, 0x13403a00d, 0xa200d, 0x11a00d, 0xd0a679c25c0ae03700a804c00e, 0x4b815c06e01f00bc04c00e, 0x460130035014807c03200f, 0xa200f, 0x4600b0038010006402c014, 0x460130038010006402c014, 0x92023005701c0080032014, 0xdeb830010c07f02080d4032015, 0x2a80d4032015, 0x2c8154032015, 0x1a80cc04a015, 0x5a80d404a015, 0x46013005501c0080032016, 0x4d80ec03801b80c804c016, 0x4d80ec03e01c00dc04c016, 0x218042019, 0x1c80d4052019, 0x2080e4052019, 0x4b806002c80e4052019, 0x3c80e4052019, 0xa0030010c08003f810406a019, 0x5e00f2076034015406a019, 0x2300980308154070019, 0x25c1240180072019, 0x3c8164092019, 0x1af4d4d85201fe0e106f81a0092019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0x35e9ac706b03500b2019, 0x6c82e4132019, 0x920132019, 0x21803c01c, 0x2080f406a01d, 0x2080fc06e01f, 0x2800c0043020008203801b80d4052020, 0xa0030010007d02080d4052020, 0x50018004101f00f0070020, 0x50018007f02080f0070020, 0xd8583a41800a90430104070020, 0x9401e40ce03501800a404c024, 0x4a00d003801800a404c024, 0x2500a803400e0052024, 0x5481a4052025, 0x3a80d4066025, 0x248060018007a025, 0x14a025, 0x4a015006801c00c0052026, 0xdeb81e40dc06702b8118052026, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x3380dc052027, 0x1a40ce027, 0x14e027, 0x19e8054028810c028, 0x4b2028, 0x6f5c0ec071033811805e029, 0x960062029, 0x4b8128054019c06e029, 0x6f5c1300860308124070029, 0xdeb89941800980430200082029, 0x15005c010007f038819c0a0029, 0x25c0bc02000f207603a01a00c0029, 0x3881a40ce029, 0x3c81a40ce029, 0x347e0f006401c40d2029, 0x1af507801c40d2029, 0x3617a3f07c03200d2029, 0x5c82a414e029, 0x7482e4152029, 0x4a805802b, 0x6e4c3c01dc0d603e01d80e106c03501a00cc05802b41480a003f01e00c002c, 0x6b01d80ad055029011802c, 0x8841d80ae056829011802c, 0x6b01d80bc056829011802c, 0xd0a679c3580ec05e029011802c, 0xd603b01ba0b0056829013a02c, 0x11083b01780b005702b414802c, 0x6b01e20cd05e02b414802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x35c0ee05f02bc11602e, 0x6b81fe0df057829811c02e, 0xd0a679c15c02e, 0x3881bc0ce02f, 0x96415e02f, 0x97015e02f, 0x82031, 0xa800e2031, 0x35380f90548218080034, 0x66304420ec05e02e016a0b0056829010c034, 0x6d01780b805a8290126034, 0x6d01e60b805a82b4128034, 0x1b405c02d41640ad0520274132034, 0xd20684c168034, 0x4ca034, 0x2300980430160070035, 0x1e60c00430200082035, 0x23009804301e40c2035, 0x99016a035, 0x2ec07e03c01dc0ac036, 0xd20684c16c036, 0x3c81dc0ce037, 0xd4e68fc1f20d005c028813008603f0154092038, 0x5e00fa079033815c092038, 0x23009804301e40aa038, 0x23009804301840ae038, 0x25c03c81800b2039, 0x40810407e03d, 0x17a03d, 0x1fc0ee03f, 0x2040fe03f, 0x17e03f, 0xcc0600218098040, 0x26412e09200c0040, 0x36ce0f907903a01b00c105b82d4140040, 0xd4e68fc180040, 0x1b9307c02040c2041, 0x1b6704081c80e2041, 0x36160e607202040f2041, 0xd7a82040f2041, 0x4b80f904302040fa041, 0x6f5b7262a012e02e4102041, 0x1bd6dc983e0102041, 0x1bd605c826010c041, 0xf906082a410c041, 0x6082f4172041, 0x5200d006702b8154092044, 0x18a045, 0x29006802c0140092046, 0x33815c092047, 0x1a40ce047, 0x1a3f0708344098048, 0x347e0c806002040e2048, 0x1a9c064028810c048, 0xdeb032010c048, 0xdeb83c019c071033813c09a049, 0x14409a049, 0x1ac70a403581a806803381600a0049, 0x1a9b067033009c04c, 0x35360e506483140a804c, 0xd646a6c2000ec07283841b00d505682800c004c, 0xe483841ae0d506683100c004c, 0xd4e87301ca0e106a834015a04c, 0x1ac8d1f83e019804c, 0xd646a6c19804c, 0x6d9c2e00f004001a00ce04d, 0x7381dc0de067832818c04e, 0x6a7419c04e, 0x35ea0f004001c40d004f, 0x5c01e007103701b00d0050, 0x7882040e2051, 0x1ac8d4d8338198051, 0x358e0e106c81e00ac054, 0x1ac706b03500ac054, 0x35e9ac707083640ac054, 0xdb3035010c054, 0xd7a6b1c1a8054, 0x6b241a8054, 0xd7a6b1c1ac056, 0x6b241ac056, 0x510218100058, 0x7082040c2059, 0x6f584b80f407603a01ca0e106a83401700ad04c02180e0059, 0x1b2059, 0x1ba05d, 0xf004001fa0e106a8340132060, 0x4001f20f407403841b80d806802e0140060, 0xdb387c42000f907903a01c20d806802e0140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x36ce1e008003dc1ea0e106c0340140060, 0x4c825c05c82d4152060, 0x25c12402e416e060, 0x25c12403e4172060, 0x2a012e03e4172060, 0x26412e0920180060, 0x9241c2061, 0x6bd41c8064, 0xce065, 0x1ac8d4d85c01e80f007403941b00c906202b414808804001c40d0067, 0x1dc0d2067, 0x12e01e40d2067, 0x3f81c40de067, 0xe6067, 0x1ce067, 0x5c01e008003881b80d8068, 0x1da06d, 0x2040fe06f, 0x1de06f, 0x37adb0b07482a410c070, 0x46010007903c41d00e607082b4144070, 0x44010007e03e41e40f107403901b00d005c02c0144070, 0x2000fe07e03c81e20e506802b4152070, 0xf804001e20e506802b4152070, 0x1bd6d8584001f20d806482e0152070, 0x1af5d1f83a4152070, 0x1fa0f907883a01b00d506802e015a070, 0xf804001e20ec074038415a070, 0x2000f907a03c41d80e806c0340170070, 0xd9cec2c1e0070, 0x542070, 0x1b6704081e40e4071, 0xa801e2071, 0x1ea075, 0x2040fe077, 0x3cc10c078, 0x1b0b07883a4152078, 0x1b0b07c03981c8078, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1f2079, 0x1b0b07303900fc07c, 0x6bd40fc07c, 0x6bd41fc07e, 0x6f041fc07e, 0x1fe07f, 0x35ea25807c03841a2080, 0xd7a83e01e0081, 0x202081, 0x45a0d806802e01600a20500264110086, 0x4620d806802e01600a20500264110086, 0x14409e04e0248114086, 0x22d0510248114086, 0x23107083601a00b805802a4132086, 0x110828813a086, 0x10e828813e086, 0x6082dc152086, 0x6082e0152086, 0x1bd607c82e4152086, 0x3e41e6086, 0x3724086, 0xd403a01700b00548298148088, 0xd403e41ca0b805682a414c088, 0x10007c83c41aa0c906202e016a088, 0x8003e41ca0d50680324170088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x7201d00e506c0334192088, 0x11a089, 0x11e089, 0x2a4132089, 0x324132089, 0x142089, 0x970192089, 0x11a08b, 0x15608b, 0x11e08d, 0x14208d, 0x12e093, 0x36c0be05c02dc14c093, 0x1a6093, 0x6a82d4132095, 0xeb03fc1ec0e106c035c1a4096, 0x492098, 0x384142099, 0x6bd4142099, 0x5c82d4152099, 0x5c82dc152099, 0x7c82e4152099, 0x5c82dc16a099, 0x7c82e416e099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x7c83841b2099, 0x663413c09c, 0x3b80fc06e835019809c, 0x70837c1ae09f, 0x7f83841be09f, 0x3841820a1, 0x4420f207503981c80a2, 0x3c41c20a3, 0x35ea0a3, 0x8841e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x9641720a5, 0x5b82bc1520a7, 0x4b20a8, 0x7e83941b00d5068032415a0a9, 0x6082e416a0a9, 0x7c82e416a0a9, 0x7e02000f9072836016a0a9, 0x7c82e416e0a9, 0x25c07483041720a9, 0x3900e507083541920a9, 0xd7a83e41d20a9, 0x7e82f416a0ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x7e83b41ca0ad, 0x35eba3f07883b41cc0ad, 0x7f82fc16e0af, 0x7f83c41de0af, 0xf804001e20ee07603a01a00b0, 0x1e60b3, 0x4ca0b4, 0x4580f907a03c81d40e807083601700b5, 0xd7a87e02000f907403601700b5, 0x7a83941aa0b5, 0x7c83d41aa0b5, 0x7c83d41ca0b5, 0x7f83dc1ae0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x13289701820b9, 0x7283341920c5, 0x6b833c1920c7, 0x3841a20c9, 0x7281980cb, 0x3841a20cd, 0x3841a20cf, 0x7f83841be0cf, 0x3c41c20d1, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x7f83841be0d7, 0x4041e20e1, 0x1af5d1f84041f20e1, 0xdeb6c2c1cc0e4, 0x1d60e5, 0x1e60e5, 0x22107f03e41ea0e5, 0x11083f81f80e5, 0xd7a83e41e20e9, 0x1da0eb, 0x35ea0eb, 0x6f5b6160eb, 0x5420f0, 0x1fa0f3, 0x35ea0f3, 0x6f5b7260f3, 0x6bd41fc0fc, 0x37ae119, 0x37ae129, 0x41812b, 0x37ae12f, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae171, 0x41a177, 0x37ae179, 0x4521a9, 0x4621a9, 0x4421ad, 0x4581ad, 0x4621ad, 0x4521af, 0x4581af, 0x4621af, 0x4581b5, 0x4581b7, 0x4621b7, 0x4381c9, 0x4401c9, 0x45a1c9, 0x4421cb, 0x4421cd, 0x43a1cf, 0x43a1d7, 0x4421dd, 0x4601dd, 0x45a1e1, 0x4601e1, 0x4381f1, 0x4401f1, 0x4521f1, 0x4581f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x34259e7, 0x347da13, 0x3535a3f, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3671af5, 0x36cdaf5, 0x3781af5, 0x37adbc1, 0x1a41, 0x1a15, 0x19e9, 0xdb3033810c04e, 0xdeb815409a0350120030010006, 0x6f5c0aa04d0120050010006, 0x6bd445210007883a01c20d005682a4144070, 0x9401e40ce03501800a404c006, 0x4001e20c80600120080019, 0x640300090040, 0x679810c067, 0x6082a4132086, 0x2a012e04001e40f107503981ca0d806a832415a0a2, 0x68fc4b80f807903a01b00d506482c015a0a905101e00e0067, 0x14809402a00d006702c0140092029, 0x4b810007c83601920c105802b4144086, 0x6d9c2e01480a004a01f208604001c40ce04902080e0052019, 0xe0043019c058019, 0x35ea0860338184058019, 0x1af507c02e0152086040019c058019, 0xd7a89704b00e105c82a410c08003c819c0c0019, 0x35ea0f105c82a410c08003c819c058019, 0x353a0f407403941c20d005682900a804c]
def ts : List Step := [⟨0xd7a83d01e00e807082b415208804302000d006703001580a8048,44,0x15803580a6815201a6053c052016601a8029c0988181025605fc05c80b702f805f40668105014a027c0da00bd017404a809680cb019802b80708198032c06540cd009d015605b80ce819c033606500c981a8⟩, ⟨0xd7a83e0152086040019c058019,33,0x117018c046c03f007f00ac03940da81b300ba013c0d901b10326019c0d401af02e006740ce01b0019e01a40188034006400bc05d012a01d4066c0cf019f⟩, ⟨0x6b1c3c01b40d604001fa0ec070837c1a00b805a82b41480a204e026410c06002b015006802c,8,0x1ee049408700b300e8018805f8139⟩, ⟨0x6bd41f0086040019c058019,69,0xf7022601a8093013e027e05980db8064018603080c3017a02f205dc0ba00f601ea047403b806c000404640ab813d00940034026811702c4011c023007e01e406400c90051008401480270130036c00c801a0031010802f405d00d2032c06540ca019300d0019c0d401af025405a00ce819c0360033c075019b00d206780cf81a0⟩, ⟨0xd7aea743981c808003c41c20d506002b4152079034019c080019,14,0x78004013400bc05101a6015004dc06580cc02da06740ce0153⟩, ⟨0x6bd41f00b8043019c058019,60,0x1aa03b8024009b010202e40d3004d0242047c08080f90214020805b81b9032e023407e806802ce05c00ce819c019e0244015004f025a05c806c00dd0328064c09500d202c806000c4017e0314036c098019201c401a406580cc00ce06a00a980f3035e03d007181b801d4066c068819f⟩, ⟨0x37ae0b905482180f20680338154070019,12,0x5801fc03b807e0234046c04101930350059c0b8019e⟩, ⟨0xd7ae8fc3981c808003c41c20c005682a40f20680338150080019,4,0x16e06e40cb808d⟩, ⟨0x35ea0f8043019c058019,39,0x22c08b814b035206f00dd81ba02fc06000c5018801b600a8098004f0324054c07100f301c6024407a01b8019e03a80688194032601a403381a8035e066c06580cc033a06700d8019f⟩, ⟨0x12e04a01f20b905102180ce060,11,0x1f8029004e023c047008b80c7032606a00cf01a0⟩, ⟨0x6bd42000f907783601700a8043019c07002c,41,0x12300e603ec07d0139031606300b30144027e01dc0360002008c01280068042008e01a00b4019d0338014402b80e2009c04a80af013d02c40648098006900ce06500c981a801a406780cf81a0⟩, ⟨0x35ea0a8043019c058019,53,0x10b013c03d40d6018e0160051004600ba00ee00a00148027037e050006081220232054c09e815e00ae045c0b100e200fc06400c90052009c04c0069006800ce05900cd816d02b006bc0ca0193035006f80de81b002d006740ce012a00d206780d0019f⟩, ⟨0xd7a83e41c20b805802a413208603380e4052019,33,0xa1011402b407081a702a005440a9814e01ea06380a2007200ee00a00138198032c0654095019a033a06700ac0194032606a009c00fd02140464091019e⟩, ⟨0x1b670b8052028012807c83c01c20d104301c40d006702080e0052019,8,0x13a02ac0d7008f01a206500c981a8⟩, ⟨0x37afb6707c83c01c20d106002180e206803380e0052019,16,0x14202b404501a7011a07080a80151029c06500c981a802d005b00b6816e⟩, ⟨0x36ce10007c83a01c20d005c02c01440a004c822010c060,7,0x3100a4814a031e061807b0122⟩, ⟨0xd7a83e41c20d105c02c0152099043019c052019,17,0x1c300b207040cd819d033803f40a700e102a606600cb01950328064c0d4019a⟩, ⟨0x35ea099043019c058019,26,0xc9004f02c407140a981c402320428034019b02b006bc0ca0193035006f80d80168033a06700950069027007000de819f⟩, ⟨0x6f5f3ce0b5054829c13007803881a00ce03801a80b0040019,33,0x16f02d201f402f0087002e0060036805000d804bc03f00070016002400e001d00040088020804d032605a00b3816a009e06400388191022e01a40cf819e⟩, ⟨0x25911085c01e00ad05202300e2068033814005e02c,5,0xd4015e0184036806e⟩, ⟨0x6bd41e008603380b004c019,81,0xe60092015406800ef00d601b00e40015002400e0004000b003800080228022008205b8096818c02ec01c40c881090210030c0c2814302c0059005f00c0021804080e380ec004c05c40c6814900ce051c0a100cb019802f403c80780192059c0ac01380386016801700e1033006580ca8194032606a00cd004f0320045c0e300fd0380066c0d781be037a06c00b4019d033804a8034819f⟩, ⟨0x35ea0f0043019c058019,67,0x18c09c813c02cc01ac036004a0392030c0860108021204080e381c300b403840cc0196032a00980cd819a01d804b4033804f032006140a1816002c805cc0c6017102ec06340a481470284032c06600bd00f201e006480fd02ce00b808b81c6037c06c00b4019d033804a80348158035e06500c981a8027007000de819f⟩, ⟨0x1af5043019c058019,37,0x1a402a603900e5018d029202f40a38079028401e0064802e0322045c0e300fd027007000df0158037a06c00b38168033a032c0ce012a019806500c9806900ce06a00d7819f⟩, ⟨0xd0986d817c0b8049819c052027,5,0x7e0226012c026819e⟩, ⟨0x6f5c45a2210eb06d83580ec07283001700b5052028813008c04301a00ce03801a80b0052019,43,0x52003f0116001202e000e001d0004008802081cc0228044804480f802ba00f40878139010c01800318196032a019c01301af02d005b008b80bd00f2059c038008d0328064c0d401970332072c0cf019f⟩, ⟨0x1bd712c88b44421d60db06b03500f107283001700b504c02180d006703000d4058019,48,0x700020009001c000401140110041017c013406101010222042000b01cd00d004a40a98157035e013c0b400bd00f2059c0960070007e02340cb8199039604c00cc0196032a06500c9802e022e01a4013013b00ce06a00c2819f⟩, ⟨0x37afac8d1f83e01ca0ce064831413008602a813c08c0300130090032014,10,0x980b1000c068c054814c013206540088026⟩, ⟨0x37ae0f807883a01ca09804301c00d206702c80c0058019,41,0x105039e0684010014d006a02d408301ab021a03a8021805b00b002700260198032c06540ca019300d006640e58129009e02f40ad817e0314036c03381a802600648071006902ae054c0d7819f⟩, ⟨0x1bd707883941800b504c02180e006703000d4058019,55,0x2400e000200440104025807e018c07380e80134031a06080bd817502e406240c501870310036006d815b01a4019c094815302ae06bc0278168017a01e40b38070007e02340cb8199039604c00c900e2033006580ca8194032606a0017011700d200980cf019f⟩, ⟨0xdeb83c41800b504c02180e006703000d4058019,62,0x81810d013e026405100b6000000400d1000100320030055003800cc011401c8086007c00780768175012406f806c00e901ce02400e88054007e01c004680d2033006580ca81940326004401301970332072c0948157035e013c0b4016702d800b808b812c00ce06a0098019201c401a403e019f⟩, ⟨0x6f5c1e20b504c02180e006703000d4058019,7,0x4c807e81d2026006480710069⟩, ⟨0x1bd7d8589701f00e4033818008203801b80d4052019,16,0x480024022005600fe06940200090019e03a4069016802d605c0038004b⟩, ⟨0x37ae0f104c02180e006703000d4058019,68,0x2a802d806d002300d6044000480c2018601bc0310002030a01940ba8178008206280c400d803a0036c09d815b03a8012c03f009700b804b804b0070026c03f009380fd011603240a101d3017a01e40690198032c06540ca019300d0019c0d40026039604a40a98157035e013c098019201c405a00b3802e022e01a40cf019f⟩, ⟨0x1bd7078826010c0700338180058019,14,0x7e80c5019201dc03c01d5032606a0098019201c401a408b819e⟩, ⟨0x6082d4152086,2,0x9900fd⟩, ⟨0xf807403601aa0c905102180e00670308104058019,16,0x356039c01980ba011c04000ca019300d0019c0d4013003240388034819f⟩, ⟨0x1bd707882d4130086038019c058019,46,0xaf812801c00364082014601bc04cc07f81d8021a027c05b00b400a600b4041803f005002340eb80d2033006580ca8194032601a003381a8004c065c0cc81cb0252054c0ab81af009e04c00c900e200d2059c0eb019f⟩, ⟨0xdeb83c4130086038019c058019,52,0x20804d4076807e007800ec015808d035a04340d580bb013e02d805900e801ce01e4029802d010601ec013807703b207580690198032c06540ca019300d0019c0d40026032e06640e5812902a6055c0d7804f02600648071006902ce05b00cf019f⟩, ⟨0x7c83c41d00e607082e01600ad04c822010c070,8,0x1ec036009100ff0252054c0ab8118⟩, ⟨0x35e814808c03e01c20d9051026410c06701c00d4052019,22,0x5001b0006007c04c00b60170027c02d81200242047c05e8198032c06540ca0193035000980cb8199⟩, ⟨0x1bd707882e010c07003380d4058019,42,0x48007a01ce036c06c018a01ec03d40ee01db01a401a0033812902a6055c0b3816d021404600d7803f033006580ca8028011a06500c981a8032e06640e5804f03520768098019201c401a4013019f⟩, ⟨0x6f5c4b210007603941b00b9050021810207903381800b804101b80d4058019,35,0x4800a0038014c008401d0085016c00900128009037601fc0d28040019e06580ca8194032601a403381a8004c06bc0cc81cb026005a00b580700050012c027819f⟩, ⟨0x5402210f005201f00f107283601aa099043019c058019,31,0xc004f805b02ba06a805f80d2033006580ca81940326019c0d401970332072c094804f032401a40ad015b0186054c08c0157019400dc0d7819f⟩, ⟨0x1bd7de0ebd358e0e106f835010206803380e006e03501800a4040019,14,0x700e601e0055801a801b00120008020816802ce012c00f80b6⟩, ⟨0xdeb83c410c07003380d4058019,77,0x25001202200d1805f0152041c021805b019c078000f80b603be03ac0ef00be0184030c0c2817e030605d40c5018801b0036c09d815b03a800ec025807e006c046c09700c803ba0400069006800ce0044094815302ae05ac0b6016d021404600650037035e01c001f8198032c0654014008d0328064c0d401970332072c02781a903b404c00c900e200d200980cf019f⟩, ⟨0x7883a01cc0e106c02e016a0b0056829013208804301c00c0034,20,0x248045403b013a00ea058c0a080c201be03600c30184031405e407b00f50252054c0ab8118⟩, ⟨0x6f5c1e2086038019c058019,54,0x2800a001a000c00d009b0130028c05b00b8013e016c0900121023e02f40f101db0258046803b81e1007e00a004680ca021406a401b81da02da03480cc0196032a06500c9806800ce06a00088026032e06640e58129035e013c098019201c401a40cf019f⟩, ⟨0x6f581c20d9051026410c041,5,0x940174048805e8100⟩, ⟨0x3c4132086038019c058019,44,0x354028005b002f006202e8075809301fc03d40f2008d023004280d48068032e06640e58129033a05840b281000314036c0ac81e3033006580ca81940326034803381a802600648071006902ae054c0d7819f⟩, ⟨0x37adaf4d6389701f00f1072838415a09804301c0082019,23,0x51405e0142016c03240188033017403ac04a01000252054c0ce80d7033004ec08b80fd012a04c00c900e2⟩, ⟨0x37adaf4d1f88842000f907883b01ca0d806802e01520a204c02180e0038,14,0x4000f1016c05700aa809f01c003700cb819901ae06600cb0195⟩]
def os : List (Nat × Nat) := [(437,0xd7a83d01e00e807082b415208804302000d006703001580a8048), (438,0xd7a83e0152086040019c058019), (439,0x6b1c3c01b40d604001fa0ec070837c1a00b805a82b41480a204e026410c06002b015006802c), (440,0x6bd41f0086040019c058019), (441,0xd7aea743981c808003c41c20d506002b4152079034019c080019), (442,0x6bd41f00b8043019c058019), (443,0x37ae0b905482180f20680338154070019), (444,0xd7ae8fc3981c808003c41c20c005682a40f20680338150080019), (445,0x35ea0f8043019c058019), (446,0x12e04a01f20b905102180ce060), (447,0x6bd42000f907783601700a8043019c07002c), (448,0x35ea0a8043019c058019), (449,0xd7a83e41c20b805802a413208603380e4052019), (450,0x1b670b8052028012807c83c01c20d104301c40d006702080e0052019), (451,0x37afb6707c83c01c20d106002180e206803380e0052019), (452,0x36ce10007c83a01c20d005c02c01440a004c822010c060), (453,0xd7a83e41c20d105c02c0152099043019c052019), (454,0x35ea099043019c058019), (455,0x6f5f3ce0b5054829c13007803881a00ce03801a80b0040019), (456,0x25911085c01e00ad05202300e2068033814005e02c), (457,0x6bd41e008603380b004c019), (458,0x35ea0f0043019c058019), (459,0x1af5043019c058019), (460,0xd0986d817c0b8049819c052027), (461,0x6f5c45a2210eb06d83580ec07283001700b5052028813008c04301a00ce03801a80b0052019), (462,0x1bd712c88b44421d60db06b03500f107283001700b504c02180d006703000d4058019), (463,0x37afac8d1f83e01ca0ce064831413008602a813c08c0300130090032014), (464,0x37ae0f807883a01ca09804301c00d206702c80c0058019), (465,0x1bd707883941800b504c02180e006703000d4058019), (466,0xdeb83c41800b504c02180e006703000d4058019), (467,0x6f5c1e20b504c02180e006703000d4058019), (468,0x1bd7d8589701f00e4033818008203801b80d4052019), (469,0x37ae0f104c02180e006703000d4058019), (470,0x1bd7078826010c0700338180058019), (471,0x6082d4152086), (472,0xf807403601aa0c905102180e00670308104058019), (473,0x1bd707882d4130086038019c058019), (474,0xdeb83c4130086038019c058019), (475,0x7c83c41d00e607082e01600ad04c822010c070), (476,0x35e814808c03e01c20d9051026410c06701c00d4052019), (477,0x1bd707882e010c07003380d4058019), (478,0x6f5c4b210007603941b00b9050021810207903381800b804101b80d4058019), (479,0x5402210f005201f00f107283601aa099043019c058019), (480,0x1bd7de0ebd358e0e106f835010206803380e006e03501800a4040019), (481,0xdeb83c410c07003380d4058019), (482,0x7883a01cc0e106c02e016a0b0056829013208804301c00c0034), (483,0x6f5c1e2086038019c058019), (484,0x6f581c20d9051026410c041), (485,0x3c4132086038019c058019), (486,0x37adaf4d6389701f00f1072838415a09804301c0082019), (487,0x37adaf4d1f88842000f907883b01ca0d806802e01520a204c02180e0038)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 437 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x26192e896c49524a11b48503fd1fd0fe47c83dd1ed8f587a43ca1e10ea473c38c1c58db46d636a1b20d4048e24511c888c44421910b08543941bd0de06e030c16d0b605682b214008484001c209b04302000ee06e03681a40d006702d01600ac04e02100c4026006 else (if page<2 then 0x46da3191748b64522271120888442a1ad0b484541fa0890188043fa9fd0fd47d13de1ea8e247103869c1ce0a6ff37e1becdf26f53749b38d926c635f1ac8d626aa3549a74d2e67032198ecc4c6182f91714b4e5a32c41614b065752b915b0acc5602ac94aca46522 else 0x6c734eda60d28690b4459fccfd67333959c6cdf66eb32d980cae63cb16d896c485f3af31794bc25b8adbd6d0b5f57f2bb55d4ade56dab5958aabd5582a95544a7152c29514a4a51524290147ea3d514288d3fa9d94ce26112f49794bc25952aa935481a4091f08f7)) else (if page<5 then (if page<4 then 0x82dc13a09704a82040fa07702d814408a04301f80f406a03101780ac03200d0027febff1fdefe57efbf4dfa2fbc7cbbe59f20f5e7a33cede6ef307963cade4ef26781bbc1ddcee57513a85d3ce96749ba49d1ae6a733388db92dc76e33715b84db66dab6cdb4ada1 else 0xa2350fa867432a18d0ba83d40d9ff4fb67d13e59f0cf827b53d69dece9672b3949c34de26db35199b4c8663f2eb971cb7e5bb2db96c4b2a5852bc95ccae254f2a394a49b646320c902c80636b1a78c9c63a3031788bbc5da2df16e8b5c59e2c515a8ab454a29305e) else (if page<6 then 0xbaedd6aeaf756b9b5cd6e5f724b91dc8ae3d71db8d5c4ae216eab6fdb5acfd66bb29d8fec5d62bb0c580abfd5fcafc57c2bcf5e6af0d756b7d5bdaddd6e2b655acad35616af957bab3d576ab354ba9fd4b2a1d4f5a55d28a941483a39d1c28df469a3351828b344b else 0x1ba4dd1ee8373fb9bdcaedf76ebb6edaced3f69bb4ace8e5bf2d18cbc50e20f0ef837c1b60d6fd97e5bf25f8efc37e0befdf7afb57d8beb5f2af8b7c4bdedef2f777b9bdc5eaef557a8bd3de56f29789bc2ddeaed1763))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 30, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 414) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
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
theorem origin2Pg414 : ∀ k : Fin 3, 6172 ≤ seedRef (414+k.val) ∧ seedRef (414+k.val) < 6226 ∧ seedMask (414+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (414+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 414 ≤ i) (hi : i < 417) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg414 ⟨i-414,by omega⟩
  rw [show 414+(i-414)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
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
theorem origin3Pg417 : ∀ k : Fin 3, 6226 ≤ seedRef (417+k.val) ∧ seedRef (417+k.val) < 6310 ∧ seedMask (417+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (417+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 417 ≤ i) (hi : i < 420) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg417 ⟨i-417,by omega⟩
  rw [show 417+(i-417)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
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
theorem origin4Pg420 : ∀ k : Fin 1, 6310 ≤ seedRef (420+k.val) ∧ seedRef (420+k.val) < 6378 ∧ seedMask (420+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (420+k.val)-6310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 420 ≤ i) (hi : i < 421) : 6310 ≤ seedRef (i) ∧ seedRef (i) < 6378 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6310) := by
  have h := origin4Pg420 ⟨i-420,by omega⟩
  rw [show 420+(i-420)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6310 ≤ i) (hi : i < 6378) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6310) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6310+(i-6310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg421 : ∀ k : Fin 2, 6492 ≤ seedRef (421+k.val) ∧ seedRef (421+k.val) < 6560 ∧ seedMask (421+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (421+k.val)-6492) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 421 ≤ i) (hi : i < 423) : 6492 ≤ seedRef (i) ∧ seedRef (i) < 6560 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6492) := by
  have h := origin7Pg421 ⟨i-421,by omega⟩
  rw [show 421+(i-421)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6492 ≤ i) (hi : i < 6560) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6492) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6492+(i-6492)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6492) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg423 : ∀ k : Fin 1, 6560 ≤ seedRef (423+k.val) ∧ seedRef (423+k.val) < 6619 ∧ seedMask (423+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (423+k.val)-6560) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 423 ≤ i) (hi : i < 424) : 6560 ≤ seedRef (i) ∧ seedRef (i) < 6619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-6560) := by
  have h := origin8Pg423 ⟨i-423,by omega⟩
  rw [show 423+(i-423)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6560 ≤ i) (hi : i < 6619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh8) (i-6560) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 6560+(i-6560)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt8 (i-6560) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg424 : ∀ k : Fin 5, 6961 ≤ seedRef (424+k.val) ∧ seedRef (424+k.val) < 7025 ∧ seedMask (424+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (424+k.val)-6961) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 424 ≤ i) (hi : i < 429) : 6961 ≤ seedRef (i) ∧ seedRef (i) < 7025 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (seedRef (i)-6961) := by
  have h := origin15Pg424 ⟨i-424,by omega⟩
  rw [show 424+(i-424)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 6961 ≤ i) (hi : i < 7025) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh15) (i-6961) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited16 i (by omega)]
  simpa only [show 6961+(i-6961)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt15 (i-6961) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg429 : ∀ k : Fin 8, 7025 ≤ seedRef (429+k.val) ∧ seedRef (429+k.val) < 7077 ∧ seedMask (429+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (429+k.val)-7025) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 429 ≤ i) (hi : i < 437) : 7025 ≤ seedRef (i) ∧ seedRef (i) < 7077 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (seedRef (i)-7025) := by
  have h := origin16Pg429 ⟨i-429,by omega⟩
  rw [show 429+(i-429)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7025 ≤ i) (hi : i < 7077) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh16) (i-7025) := by
  simpa only [show 7025+(i-7025)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt16 (i-7025) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7077, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State16) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs421 : i < 421
  · by_cases hs417 : i < 417
    · by_cases hs414 : i < 414
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs420 : i < 420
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
  · by_cases hs424 : i < 424
    · by_cases hs423 : i < 423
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
    · by_cases hs429 : i < 429
      · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin15Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State17]
  by_cases h : i<7077
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7077 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7077) hj
    change Sat f (wantedMask (i-7077))
    rw [q]
    exact outGood f good _ hj
