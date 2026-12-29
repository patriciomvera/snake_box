import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xdc903c803c004, 0xe005, 0x520250079038819c0920300148064010005, 0xb605200f807903681a00c80490230064010005, 0x4a01500790148098010005, 0x1a806402a005, 0x9402a005, 0x5200f20680268124032005, 0x1680a404a005, 0x11404a005, 0x4a00d003801680a404c005, 0x9401a007003501800a404c005, 0x49012806001a00c003801800a404c005, 0x4a00f206701b80b4052005, 0x4a015006701c00b4052005, 0x25806c01d80b4052005, 0xa804b012803380e0052005, 0xa802500a803400e0052005, 0x15004a01e20e907280e0052005, 0x342812c05600ec052005, 0x1ac6d4d05201e20d10338134052005, 0xa802500a803380ec070005, 0xa802580a8036019c076005, 0x342824809602b0076005, 0x34282a009602b0076005, 0xd850330098005, 0xd4d052019009803c81a009a005, 0x22c05601b007802e006, 0xbc02000fc07903a01a008203601700a404e006, 0x31817c0b805b82bc158096044021c05c006, 0x3e01cc0c105f02f01700b7053028013e08e044021c080006, 0x1b9207403401920af05482640ac006, 0x116831814c096047022010e006, 0x8c02600b003800c8058028008, 0xcc6046013005801c0080028008, 0x8c02600b0038010006402c008, 0x9401a00700300148098048008, 0x9401c40ce03801b80a4048008, 0x9402a00f206803380dc052008, 0xa401c40d006702c015c092008, 0x290110048014009, 0x7600b, 0x9482b007803001700b404800c, 0xcdd00b403c00d, 0x76013, 0x46013007903080a4032014, 0xcc6092023007903080a4032014, 0x12e017, 0x6a68130018, 0x104042019, 0x2f012804001e40ce05801800a4048019, 0x3c80e4052019, 0x28009902080ec052019, 0x4b014002080ec052019, 0x96028004101f00f0052019, 0xbc02000f2068033815c070019, 0x2800790388104076019, 0x1400400104076019, 0x1c00a0030417c0b805a82b4076019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x8903c819c0b2019, 0x920132019, 0xcdd663403c01c, 0x7601d, 0x7601f, 0x50010004101f00f0070020, 0x50018004101f00f0070020, 0x353414006001e4076020, 0xcdd0260082021, 0x142021, 0x76023, 0x4b00e204d01e00b4054024, 0x4b815c07103380ec05e026, 0x8440ec06e034019c08c026, 0x8600ec06e034019c08c026, 0x3380bc052027, 0x3380dc052027, 0x1a40cf386b81820aa047019c052027, 0x35340c105f819c052027, 0x19c08e027, 0x1bc0ce027, 0x1dc0ce027, 0x14e027, 0x43819c076028, 0x1a9a08c82a00e406a03400e005a029, 0x15005c0100071033814005e029, 0x1c4062029, 0x26c07903380ec06e029, 0x1920b102000ec070029, 0x3c8104072029, 0x6f581620a9038819c076029, 0x685025c08f043819c076029, 0x3c81a40ce029, 0x960152029, 0x7602b, 0x66e82000f807603981820b805b82d415e0ad053029014008e043810007602c, 0xd603b01ba0b0056829013a02c, 0x11083b01780b005702b414802c, 0xd0a679c15802c, 0x4ba02c, 0x5c01e007903881b809a02d, 0x97015a02d, 0x4001820be05c02bc1580a6050023808002e, 0xd0a679c35c0be055029810e02e, 0xd0a679c15c02e, 0x6a6815c02e, 0x3881bc0ce02f, 0x82031, 0x2e807c03a81900a8034, 0x4ca034, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0x5e010007903b01a00b0038, 0x7a03b, 0x7e03b, 0x33741c008003041700b7056828008003b, 0x6a701d20e5054826009003b, 0xdeb81e40ce03b, 0x9e04e021c0ce03b, 0x2e40ce03b, 0xdeb03900ce03b, 0xd603b, 0x3440e203b, 0xe603b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0xcf4030414203b, 0x33740c105f82f416a03b, 0xdeb03f81f803b, 0x33cc03b, 0x361603b, 0x6f5b72603b, 0x26412e09200c0040, 0x1a907f83041700ad050026410e040, 0xd484001ca0c105c02b410e040, 0x4001d00c105e02d41520a60520280110040, 0x2000e806082d415a0a90530280110040, 0x7001820be05e02e0140040, 0x7002000c105f02e0140040, 0xdeb68fc180040, 0x6a68180040, 0x4081e40c2041, 0x4081e40e2041, 0x29006802c012408c044, 0x18e047, 0x6a68190048, 0x5c01e008003881b80ce049, 0x2d807c03801b40c804c, 0x6b1819c04e, 0x1c40a204f, 0x3881bc0ce04f, 0x6c281ac056, 0x3c81dc0ce057, 0x6e481c0060, 0xa802e007903881b80d0061, 0x2c40e0064, 0xce065, 0x1ce067, 0x1da06d, 0x1de06f, 0x4001e20ec07403401700a90530290110070, 0x4001e20e807283401700ad0548298110070, 0x46010007903c41d00e607082b4144070, 0x7c02000f10728334152070, 0x7c01e20ee07603a01a0070, 0x7c02000f107603a01a0070, 0x6e481e0070, 0x542070, 0xa801e2071, 0x1f2079, 0x1bd607f03f00fc07c, 0x6bd40fc07c, 0x202081, 0x1a906802c015a0a004f0238110087, 0x264112087, 0x2a4112087, 0x324112087, 0x970112087, 0x7403841ae0c9053025811c087, 0xf883401600ad04f026411c087, 0xe806302dc1600a9052026411c087, 0x11083b01780b0056829011e087, 0x2bc11e087, 0x33c11e087, 0x6b82dc12e087, 0x6a01d00b805782a4148087, 0x5782a414e087, 0x5b82a414e087, 0x31c14e087, 0xd403a01700b505782b4152087, 0xd403a01ca0b805b82b4152087, 0x67832418e087, 0x6b832418e087, 0x3b01a00bc05802b41540a40500238118088, 0x8801a00b00500238118088, 0x8a41a00b00500238118088, 0x116834019a0c1058027411c088, 0xd403a01700b00548298148088, 0x88c1b80bc050027412808c, 0x2b413a08d, 0x33415a08d, 0x5a8274132095, 0x492098, 0xd4d66e8142099, 0x6a01d00b505682a414c099, 0x5e82d415a09d, 0x6082fc16e09f, 0x92438010006082f01700a0, 0x6a681c20a1, 0x6f5b47e0a3, 0x7282d415a0a5, 0x124039416a0a5, 0x150039416a0a5, 0x4b20a8, 0x7883a41ca0a9, 0x6a81580ab, 0x6a815c0ab, 0x4ba0ac, 0x6082f416a0ad, 0x7883b41ca0ad, 0x7e83b41ca0ad, 0x1620af, 0x6082fc16e0af, 0x1820b1, 0x7f830417e0b7, 0x8083f41e20c1, 0x8083fc1e20c1, 0x3c41a20c9, 0x7883a41ca0c9, 0x12e03a41ca0c9, 0x22108083c41ca0e1, 0x3b41d20e5, 0x5420f0, 0x6f5b47e0f3, 0x40a117, 0x41a119, 0x42a119, 0x408129, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x40812d, 0x41212d, 0x41812d, 0x43212d, 0x40a12f, 0x41812f, 0x42212f, 0x43212f, 0x40a137, 0x41a137, 0x420137, 0x428137, 0x410141, 0x418141, 0x420141, 0x432141, 0x41a149, 0x42a149, 0x430149, 0x42a161, 0x41216d, 0x422171, 0x428171, 0x430171, 0x41a175, 0x41a179, 0x420179, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x43a1af, 0x4401c1, 0x4461c1, 0x4501c1, 0x4461f1, 0x4521f1, 0x9704b0248, 0xa844b8248, 0x9744b2249, 0x4ca249, 0xa804b8258, 0x542259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x21d0d703e018e0b7053028013e096047019c07602e, 0x10e83e01cc0c705f02e016e0a6050027c12c08e, 0xa004b816a0ae05682a414807903380ec058026, 0x5a828013209603c819c076018, 0x9481f00f2071034019c09203801a0064010005, 0xd6303a01ca0c905c02a414808804381c40de067, 0x16a0a9050026412c079038819c076026, 0x12c07283241780b805a82c0140099047021c0e203b01680a4032005, 0xdeb058029014007603941920c606082e016e0b505802b414009904b02380f207101d80b0052019]
def ts : List Step := [⟨0xb5050026412c079038819c076026,68,0x9a026c04e809901380310062809502700380076812400cc04dc06f805b012001cc01b001300b4017804b01060216042407c810001f804d007a80f701ec03cc079000401b404d8040007500ec04a8095812c025c021c03d807c000003b80948127010c010c0440028009200a4016005f00660158041007900e2048c0200133⟩, ⟨0xd8503c41d80e8064831c1700b505682a414809904381e40e006803380e004c019,17,0x4c014804480548037023c027405881150138029406880c50182025405980e8⟩, ⟨0x4b81d00c605a82c015a0a9052026412c07903380ec058026,29,0x116004002f805f8132020a040402d007201720178095012b025804b8043807b000200000770129024e0218021808800ac02cc0410079⟩, ⟨0x6482d415a09904b01e40e006701d80b004c019,40,0x174045006f80b901860240039803400b4041808080fe01fa04ec09d00da024801980948127010c04ac096012e010e01ec02f803300ac020805000a101b202b007480e000f802ac0440079⟩, ⟨0x37ac1a907883941700ad050026408003b,11,0x2bc073008a011602000408082012004a40938086⟩, ⟨0x1bd608083c418203b,3,0x21407380e6⟩, ⟨0x1920b5056828013209603c819c076026,37,0x11f023a02a806a013e01be024001b010601ea048800500680278038003a807600f600000770129024e0218021805f006601580410040026603a007480ab0272022003e0079⟩, ⟨0x15002b00d003b01c00a404c005,11,0x3d007d000a00300194043012a025604b00970087⟩, ⟨0x24903c81c00ce04901d80b404c019,28,0x130001c00b0109021803e403000f601e604880050068010002840a000ac0066017c02b0082000003b80948127010c010c0440079⟩, ⟨0x2520f105a82b41520a405002640f206701d80b004c019,14,0x5f013d026400d008300fc01ea03c803d80560104036c03e0079⟩, ⟨0x6f584920f107282e016a0b005682a41480a004c810007602c,14,0x8d806401a8030809f00df027a02400948127010c020807000db⟩, ⟨0x5a828013209603c819c076026,51,0x25409d809401fc04200048106020a009001a006e0286050806d80da024801980a0803b012c04fc0a000d9015602800560139025804b804380a100f601f000000ee0252049c0430043011000a002480290058017c0198056010401e40200133⟩, ⟨0x16a0ad050026412c079038019c07602c,40,0x196018c06900cc019c01e8098011a0232045408981140172034406d80da02480198057005500e6013c09580e2017601b0027014400ac04b009700870104036405600e000f802ac0440079⟩, ⟨0xb5056828013209603c81c00ce03b,70,0x5c00aa003c03a409f00df00a2025800a00900006026001b0016020c042408600f901ea03d8079801000c00488034014501c0020003a80760142028803d80ae00f8000400000ee0252049c043004300500124014802c00be02cc0198040026601540290073009e04ac07100bb00d801380a20056025804b80438082015802ac0440079⟩, ⟨0x5a828013209603c81c00ce03b,45,0x5001b8046808c00900226045001a00ca01b6041006d00f90248006006f014601b202ac056012a025601ec03e000001dc04a4093808600860220059813300aa038805d806c009c051002b012c025c021c0410079⟩, ⟨0xac05002640f207103380ec04e019,54,0x58803700d2007c02880ea0120025801a0002001c04100888108005403e407d00080056004c03280de00ea04a8095807b024c01f0000800001dc04a40938086008602200140049005200b002f803300aa02ec036004e025804b8043807e00b201580410079⟩, ⟨0x1d00d005b82b41520a6052028013209603c819c07602e,17,0x130023402c808980b9019401ec05700b301c402ec036012c025c021c0410079⟩, ⟨0x5a82a414009904b01e40ce03b,63,0x1880588090012e00d00870107021204280010134012c03a8076014900d002b4091012500c00200051007b015c049800000ee0252049c0430043011000a002480290058017c01980710246010002a805300e6013c09580bb00d80138096012e010e01f802c80560104035c0a40147028804cc03e0079⟩, ⟨0xb505802b41500a004c82380f207103380ec05a019,36,0x1be024009b8034012c041807c813401ea03cc0070080025804b8043807b00f800000770129024e0218021808800500124014802c00be00cc02b008200f201c40918040⟩, ⟨0x7882dc16a0af0568298140079033810007602c,16,0x27c01880480129024e0218051007b015c049805d808201ae038003e0079⟩, ⟨0x2d414009904b01e40ce03b,51,0xf00378074003804400888105012600d00a600ed024801980a580da029405200a380bb01c401cc036004f00a8013802a814400e2048c020003302660200040812b025804b804380a1000200000770129024e0218021808800be01580410079⟩, ⟨0x2a013008903c81c40ce03b,44,0x42001400d8134004e025801f80b5010000040140049005200b002b805f00fa01fc077810901ec016808000f2001c019809000da019e00000770129024e02180218088006600c0096012e010e01580410079⟩, ⟨0xb505682a014009803c81c40ce03b,57,0xe30074037408e8118018c0320063814e01be039006680900032028c03980380094003c02d005e020c03e408000fc01ea03cc079000e0010019809000da00ea0184095012b00f600000770129024e0218021808801b0033c03e0033006004b0097008700ac020803c807e⟩, ⟨0x97030417e0b7038819c076029,10,0x25806b00a2038c043012a025604b00970087⟩, ⟨0x2520b705a82c015a0a60500238110079038819c076019,29,0xcc019001e808e801e0074054006f80900070041807e00f501e4028803d80ae000200000770129024e0218021808800ac020803c807e⟩, ⟨0x9403401820bf05e02dc1600ad052028011c08803c819c076038,28,0x18e019007080cc001402bc03d005101ca038c0698080010204b0097008700f800000770129024e0218021808800be01580410079⟩, ⟨0x94034016e0b505802b414c0a405002381100790338100076038,22,0x6600c800f4047400f008e02a4037c04800a200f602b80410001000003b80948127010c010c0440079⟩, ⟨0x16e0b5056828012c08e03c81c40ce03b,56,0x13c027c05b8135013801e004b0037000404340888108020c041401c809302a60544060012d025e02c0040808000f600000770129024e0218021808800500124014802c00be0360067807c006600c0096012e010e01f802c80b400ba0494030014f029a01580410079⟩, ⟨0x130079038819c076037,39,0xb40448070000c019801c000b004a003408280f101ea04040818102009e016800000ee0252049c0430043011000a002480290058017c0678033006004b0097008700b201580410079⟩, ⟨0x5a82b414009603c81c40ce03b,62,0x4680780162003001c000200b0027c083010f01e8042004d006d009c03f807f80fd013201ac02f00bc01760550060012500c002d00a7812d025e02c00408080025401f000000ee0252049c0430043011000a002480290058017c06780330060016402b008200f201cc0aa814d025604b00970087⟩, ⟨0x2d414009603c81c40ce03b,78,0x3d00c90262007408b011302a00328048001900f001b001c006700bc0008029804e01800174082010f01f803d00840140015a036807c80fb01f003e805b01210240019400b80de02ac01cc0aa805900fc04b409780b001020200095012b014401ec0570001000003b80948127010c010c0440028009200a4016005f01b0033c03e003300600534096012e010e01580410079⟩, ⟨0x1bd615004a01e20b705a82c01480a00338100076038,24,0x11e047004201150118032806000b40024005403d812600f80000077004301100158041013e012004a40938086⟩, ⟨0x4001e20e506082dc16a0ad054828010e040,4,0x11a036c06000b4⟩, ⟨0xb705a8280130079038019c08003b,48,0x1d202a800d0014013000580ac811f023a01dc07000170212043007c80f601e60560040012a025601ec093000001dc010c02f80d8019e01f00198030025804b80438056010402b005000a1027c02400948127010c02ac0440079⟩, ⟨0x5a8280130079038019c08003b,45,0xc20264004800680260116041407f00f502800404081004f00b401c80ad013e012004ac03d800001dc04a40938086008600a002480290058017c06c00cf00f800cc018012c025c021c02b0082015802ac0440079⟩, ⟨0xb505201e40e006702080ec06e019,41,0xa7013c045c04900b1017c00e40990012001a009808280fe01ea05000808102009e0168051007b01ac01f000000ee0252049c043004300500124014802c00be00cc02b0082015802ac0440079⟩, ⟨0x23008002b41520a603c81c00ce04d02080ec070020,30,0x8380440214024800a009e014c029c03a8076025804b804380a200f6035800000ee0252049c043004300ac02d004100db0156022003e0079⟩, ⟨0x150092035c1aa05602980f206702080ec070020,27,0x114028810400d4013807c80dc0280005c03a8076025404ac096012e010e00000770129024e0218021808800be01580410079⟩, ⟨0x2300f8040015a0a905301e40e006702080ec070020,14,0xc815d0150021c03e000001dc04a40938086008602ac0440079⟩, ⟨0xb70548290130079038019c08203b,58,0x300320044044407a00f0007c041404f004401d602c40af815e023c046808c0117022a044c08a00ca01b6030005a007500ec01ec03e0041024c010800000ee0252049c043004300500124014802c019e00cc02b00820158028005080ab011001e40370031006004b00970087⟩, ⟨0x16a0a004b01e40ce03b,32,0x20c03d401a801101b40580039815c02b602b00ab803301b000c0067814d025604b0097008700f800000770129024e0218021808800be01580410079⟩, ⟨0x5081e40ce03b,38,0x30032005c044407a00f0020a01b8049003e0060033c0230091013c034004180d5009004a0095012b025804b80438041024c010800000ee0252049c0430043011001580410079⟩, ⟨0x106826012e07903380ec070020,21,0xbd013801cc01e805a00460404078012b005001580410079009200a4016002f006004b00970087⟩, ⟨0x16a09803c819c08203b,24,0x2c001cc06d015c006a00e0082816301b0011c01800cf025604b00970087024c01f00b0816200b801580410079⟩]
def os : List (Nat × Nat) := [(313,0xb5050026412c079038819c076026), (314,0xd8503c41d80e8064831c1700b505682a414809904381e40e006803380e004c019), (315,0x4b81d00c605a82c015a0a9052026412c07903380ec058026), (316,0x6482d415a09904b01e40e006701d80b004c019), (317,0x37ac1a907883941700ad050026408003b), (318,0x1bd608083c418203b), (319,0x1920b5056828013209603c819c076026), (320,0x15002b00d003b01c00a404c005), (321,0x24903c81c00ce04901d80b404c019), (322,0x2520f105a82b41520a405002640f206701d80b004c019), (323,0x6f584920f107282e016a0b005682a41480a004c810007602c), (324,0x5a828013209603c819c076026), (325,0x16a0ad050026412c079038019c07602c), (326,0xb5056828013209603c81c00ce03b), (327,0x5a828013209603c81c00ce03b), (328,0xac05002640f207103380ec04e019), (329,0x1d00d005b82b41520a6052028013209603c819c07602e), (330,0x5a82a414009904b01e40ce03b), (331,0xb505802b41500a004c82380f207103380ec05a019), (332,0x7882dc16a0af0568298140079033810007602c), (333,0x2d414009904b01e40ce03b), (334,0x2a013008903c81c40ce03b), (335,0xb505682a014009803c81c40ce03b), (336,0x97030417e0b7038819c076029), (337,0x2520b705a82c015a0a60500238110079038819c076019), (338,0x9403401820bf05e02dc1600ad052028011c08803c819c076038), (339,0x94034016e0b505802b414c0a405002381100790338100076038), (340,0x16e0b5056828012c08e03c81c40ce03b), (341,0x130079038819c076037), (342,0x5a82b414009603c81c40ce03b), (343,0x2d414009603c81c40ce03b), (344,0x1bd615004a01e20b705a82c01480a00338100076038), (345,0x4001e20e506082dc16a0ad054828010e040), (346,0xb705a8280130079038019c08003b), (347,0x5a8280130079038019c08003b), (348,0xb505201e40e006702080ec06e019), (349,0x23008002b41520a603c81c00ce04d02080ec070020), (350,0x150092035c1aa05602980f206702080ec070020), (351,0x2300f8040015a0a905301e40e006702080ec070020), (352,0xb70548290130079038019c08203b), (353,0x16a0a004b01e40ce03b), (354,0x5081e40ce03b), (355,0x106826012e07903380ec070020), (356,0x16a09803c819c08203b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 313 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2c8163cb125872bc959cacc5652a89490a4652128d9430a044c72168e547283891838b7056427413408c04382150f987b43b61540a8052028c14209e04a024e10808384181fe0ef07483941c80e306c03501a60c906383141840b7050022410604e0220108048014 else 0x5b92dc56dab6c5b5ada96d2b565a72d29692abb53ea9e94dca424f7271d34c9924c7a5a52a2949490a3891b88d546522b5142896439a0c506081b404200cfe07e93eb1e2cefc77c3bd9de4ece7653ae1d64eac7543a41c18dde6bb3541994c9e64e30d9778b685ab) else (if page<3 then 0x93dc9da4a724391fc8f6465231917488a44321f90ec83e3731a78d346762b913a89cc48e2430dd86a430e1830a584e416e0490177d9bea1db8ed571ab8adc4ed5769033c99b2c8f62db12986cc3460eb0617f0bf75fa2fc97c4ba15cf2e75736b895c0adf96f4b79 else (if page<4 then 0xbe1df06f817bebde5ee6f717b7bd7debaf5b7acbd5deaaf37799bc8ddfeeeb73ab91dae2d6d6aeb315986c0b5d5ae15706b6d5b5ad3568ab3959bac8d586a6152fa94d4029a54b1a4fd20287f434a13ceee6913389904b465752b3958cabe52d295942ca1250727c else 0x19a4cd1668733b99accc665731f988cb6e5b32d796acb4659f2cd965cb2658b2a9952ca8653b29b94cc98e4c319b8ccc65e29714189ac4c625f12b894c49e1b70d985fc2de16b0b384bc20e00f005800bf85fbafdb7ecbeb5f56fa97d2))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 48, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 304) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg304 : ∀ k : Fin 9, 6522 ≤ seedRef (304+k.val) ∧ seedRef (304+k.val) < 6565 ∧ seedMask (304+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (304+k.val)-6522) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 304 ≤ i) (hi : i < 313) : 6522 ≤ seedRef (i) ∧ seedRef (i) < 6565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6522) := by
  have h := origin1Pg304 ⟨i-304,by omega⟩
  rw [show 304+(i-304)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6522 ≤ i) (hi : i < 6565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-6522) := by
  simpa only [show 6522+(i-6522)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-6522) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6565, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs304 : i < 304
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
theorem osLen : os.length = 44 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 44, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<44) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<44) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State2]
  by_cases h : i<6565
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6565 < 44 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6565) hj
    change Sat f (wantedMask (i-6565))
    rw [q]
    exact outGood f good _ hj
