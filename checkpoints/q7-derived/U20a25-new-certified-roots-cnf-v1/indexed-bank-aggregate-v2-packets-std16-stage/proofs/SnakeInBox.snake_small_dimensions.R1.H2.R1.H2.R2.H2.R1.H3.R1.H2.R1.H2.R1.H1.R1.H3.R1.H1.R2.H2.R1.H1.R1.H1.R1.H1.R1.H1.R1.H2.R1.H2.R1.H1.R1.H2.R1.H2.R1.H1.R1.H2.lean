import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x34012005, 0x248064012005, 0x94012005, 0x114012005, 0x16807401a005, 0x37ae09802e016008202000e8064028005, 0x6402a005, 0xcd104601300580248104040005, 0xb404a005, 0x32815408a005, 0x10e831814c096047022010e006, 0x112831814c096047022010e006, 0x4600b00380100064028008, 0xcd1046013005801c0080028008, 0xda76c8747c21410885b026c10007f83f41e20c805f02c015208e044021c0f8079038016009204101c00a0028008, 0x4700b803c010007402800c, 0x4700aa04d01e008003a00c, 0x8240d803c01800b404800c, 0x8440d803c01800b404800c, 0x6f5c0d803c01800b404800c, 0x11a00d, 0x19d012586401c20cd0580280110010, 0x65d8120010, 0x34d8140060020008203c01d0080032011, 0x1a6c02080e8062011, 0x41a07202d01580a8012, 0x42a07202d01580a8012, 0x43007202d01580a8012, 0x32ec013, 0x4600b0038010006402c014, 0x8c01e40ae03801b8080032014, 0x1ac608e02b412208d02a80f0040014, 0xd796b1823810007e83941b80c905802b415209103e00f0040014, 0x8240e803c01c00c8048014, 0x8340e803c01c00c8048014, 0x6f5c0e803c01c00c8048014, 0x8240e805c02c0154088014, 0x8340e805c02c0154088014, 0x8600e805c02c0154088014, 0x1b807c032017, 0x2b80dc032017, 0x1f80dc066017, 0x3b80dc066017, 0x1af4d6385e01000790340160070017, 0x12e017, 0x6688130018, 0xd360300042019, 0x3a81c00d80438180082019, 0xce8092c03c01c, 0x668813801c, 0x92c03e01d, 0x10407a01d, 0x3e817409a01d, 0x3e81740aa01d, 0x3e81840ba01d, 0x674013c01e, 0x2080fc06e01f, 0xa0030010004101e00e005e020, 0x14003f81c408203c01c00dc060020, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0xa0030010007f02080f006e020, 0xa0030010004101f00f0070020, 0x1a3e053821c05c028, 0xd3602c4122028, 0x152029, 0x68f805c02c, 0x67f015802c, 0x5e02d, 0x3881b409a02d, 0x3881b40ca02d, 0xd1f03fc1e20c9054827c10e02e, 0x68f815c02e, 0x2080fc06e02f, 0x1a6c0388104074031, 0x162031, 0xe6033, 0x68f816c036, 0x3c81dc0ae037, 0x3c81dc0ce037, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x172039, 0x1a6c06002e808003a, 0x2f407e03e01ec0b403a, 0xd3668fc17403a, 0x674049603b, 0x1f408203d, 0x17e03f, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0xda76c842f007903b01d00e2041, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x6a68190048, 0x5700f806002e81680a804c, 0x27e133092c0f404c, 0x6b1819804c, 0x1b22d6381680ac054, 0x6bc80ac054, 0x42807c03c01d40c8054, 0x1d40ba055, 0xe6055, 0x1e40ea055, 0x1f40ea055, 0x1aa055, 0x6eab58e0f803c01c80d4056, 0x6bc81ac056, 0x3645af307003680c005a, 0x3755b7c06d01cc0cc05a, 0xd906bcc1b405a, 0xd916bd41b405a, 0x674049605b, 0x4081f40da05d, 0x4081f40f605d, 0x1ba05d, 0xd9103800e6060, 0xd916b1c1c0060, 0x6c801c0060, 0x92c1c2061, 0xda76c840cc064, 0x3c81c40d2065, 0xe6065, 0x1e40ea065, 0xda76c841cc066, 0xe6067, 0xd9083e01e00ea03c01c80e006a, 0xdbf6c841d40e906482a40e006a, 0x36f5b1f07803a80e006a, 0x36fdb4f07803a80e006a, 0x3721b1f07903a80e406a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6deb64206a, 0x34d806b, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0x1b50d9183e00f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0xea073, 0xee073, 0xf6073, 0x6eab58e073, 0x1f40f2075, 0xdd56c841f0078, 0xdd46e441f0078, 0x27e133092c19807a, 0x7f83f41f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0xe807383241600a904b0238110087, 0x3941b00d006683241600a90500244110087, 0xf106c03241600a90500244110087, 0x33a024b0c8034019a0b00500244110087, 0xc8038419e0b00500244110087, 0x22507403601a00c905802a4110087, 0x548244112087, 0x4f824411e087, 0x57824411e087, 0x57827c11e087, 0x6b827c12e087, 0x5782a414e087, 0x7382a414e087, 0x67832418e087, 0x6b832418e087, 0x73832418e087, 0x6401a00b00488238118088, 0x6401a00b00500244118088, 0x10e02c01580a004e024411c088, 0x64019a0b0050024411c088, 0x6401a00b0050024411c088, 0x3500e805802a414c088, 0x34d808b, 0x56827412208d, 0x6781bc0be050027c12c08e, 0x8741dc0be05802bc14c08e, 0x8901dc0be05802bc14c08e, 0x708344192091, 0x788344192091, 0x70834419a091, 0x7883841a2091, 0x43a0f206d03581a8092, 0x136093, 0x2e4152099, 0x49609a, 0x92c13e09d, 0x7f83841be09f, 0x8841e80ec07403941880a4, 0x1720a5, 0x7482e41520a7, 0x2e416e0a9, 0x3041720a9, 0x3e41720a9, 0x7483941920a9, 0x1b4ed9083a41920a9, 0x68f815c0ac, 0x15e0ad, 0x7e83b41ca0ad, 0x7f83bc19e0af, 0x4ce0b6, 0x17a0b9, 0x1ea0b9, 0x67404960bb, 0x7f02000fd07d03d01b80bc, 0x4940c0, 0x7283541920c5, 0x3641ae0c7, 0x7083641aa0c9, 0x7083641ae0c9, 0x4fe0ce, 0x363c0da, 0x67404960db, 0x8083fc1e20e1, 0x21d07903a81cc0e4, 0xda76c841cc0e4, 0x6eab6460ea, 0x34d80eb, 0x8083fc1fa0f1, 0x408119, 0x410119, 0x41a119, 0x420119, 0x42a119, 0x432119, 0x37ae119, 0x41211d, 0x41811d, 0x42a11d, 0x43211d, 0x37ae11d, 0x40a137, 0x408141, 0x410141, 0x418141, 0x428141, 0x37ae141, 0x41215d, 0x41216d, 0x41a179, 0x430179, 0x40a17b, 0x41817b, 0x438191, 0x440191, 0x448191, 0x43a19f, 0x44a1a9, 0x4381f1, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x358da9b, 0x3641ac7, 0x3755b7f, 0x37adbab, 0x43a0f207883a81d20a9, 0x3640073, 0x36460f807501e00e406a, 0x6f5c0c20550208074032005, 0x32210007903c41a00ba05802a4110087, 0x1b4ed9083c41d20a9, 0x36fdb2307503a4152070, 0x19d0cd10384142091, 0x1a6c08c03001740980480160074005, 0x6f5b753b2107e03e0102041, 0x6c841f008003b01d00b00410100064028008, 0x3fa10007f83f41f00f207883a81d00e006c82c0130091, 0x1a3e133092c3f810007f83f41e80f107403701780b0054824410e07a, 0x1baad3603c81c00b905482740f8058, 0x9984960ff07e83c41a2091, 0xd3607f42000ff07e83c81e20e805c82a40b001d, 0x1af2d36030013009002c00e006e01d, 0x1ac6d3607f41fa0f205c82a412207c03901840b001d, 0x1a6c0a082000f207203201680b003801b8080032014, 0xf407903a01ca0da06483181740b0054829814809f04e026c122087, 0x8003f41e80f107403941c00da06482c015a0a904e024812208a, 0xf804001fa0f10740334160091, 0xa003000fe06102080f006e020, 0x1c00c004001840b405802681040700370100074032005, 0x6f5f5e406102c01040700370100074032005, 0x1baad9069b01e40e005c82a40f8058, 0x3755ba8dbdec841b405a, 0x37adba9dbe6c8b643a6c08c02e415207903901840b001d, 0x1baad3603c81c00b905481f00c2058, 0x21906002000e805802080f00700370120080032014]
def ts : List Step := [⟨0x369db21d7903241800b0054827c11c08804382000f207402c010407803801b8090040019,12,0x15a028c038808200a0014802980fc0254002000000cf⟩, ⟨0x3753b7cd90ebcb535a6c05c82c015209f04702201000790390160078009,40,0x92023404f804c01da00fc01d803e0040047c034808100da04ac032000400060150018007600aa013c02b80d700b0032c00400000144030c06280d9019800bc0620106020e0224072808c⟩, ⟨0x3753b7cd90ebcb535a6c05c82c015209f047022010007c03c81c80b003c,46,0x32001000920398046805a013e0130020003f007600f807b80fa01e6027407580ea01d0039c076800e0258010c02a003000aa013c02b80d700b0032c00400000144030c06280d9019800bc0620106020e0224072808c⟩, ⟨0x3753a6c08c84001e40f107402e415209103f01f00b001d,44,0x2c004405980790222046402b011b023803b807e809f013a03a007380ed01aa035806a00cb006001d802b8008000000bc0620106006a015402c00d70084010c05480aa007200d008380a20186031406c80cc⟩, ⟨0xdd569b01e40e005c82a40f8058,76,0x1e40458010812101a002b809000b301c6044405880a3017e01a4038802e00c8008000f8009025c0448046805f00c602840968089015402a40210092023a042403d007200f604a409380990116049801c8035006800cc08d00b90118010c02a00c901ac0334018007601c00154027805701ae016006580080000028806180c501b2033001780c4020c041c07200e5⟩, ⟨0x37540f807002040fa041,4,0x13201f0031005d⟩, ⟨0x3755b21d3603c81c00b905481800b001d,59,0x98005803700fc0074028005101d803a008b800e0258022405500a90084024808e810900f401c803d801e020a010c02a0030009e015c06580080000028806180c5005e031008300e401ca0164098005500b0035c01c8034024e022c04600e000ec0364066010701300264066812f⟩, ⟨0xd1f046418008002e01040780380100074028005,8,0x88001801d801101ee03b807580e8⟩, ⟨0x6f5b755b7cd90e9b02300b905481840b001d,15,0x1cc041812801c8039404c80cd024e022c04600e000ec03640660107⟩, ⟨0x1baad90e9b01e40e005c82a40b001d,36,0x4801380778092002204cc0020002001e04c800380380262026004c80540060015c00400000144030c062802f0188041802c8130025e015402c00d701b2041c06600cd⟩, ⟨0xdd569b01e40e005c82a40b001d,40,0x4e01b80778069002200a80010005003e003c099003800f801d009a0054006001d8070004f00ae032c00400000144030c062802f0188041802c8130025e015402c00d701b2041c06600cd⟩, ⟨0x6eab4d80f207002e4152058,31,0x3a407b001f008000a401d0032026a04c002c812f00a803340180055009e015c06b80580196002000000a20186031406c80cc005e03100830107⟩, ⟨0x35e7a6c07c03801b407d03a81740b401d,7,0x43c0390098007003940460094⟩, ⟨0x36fdaf3d1f09984960ff07e83e01e80f207503801b80da05e02c0152098048821c0f40700300168082019,7,0x46408c00e6022602380390031⟩, ⟨0x69b01e40e005c82a4100058,84,0x21201a00320113016002e00068103017a034c06f0066024804e002b009e026e03f800d8069012601ac04a002500560168050004100940130020003f007600f8072801e020a035406b00cd01a801d8070000101f00024021004301520010007802e005402a801c8115006a01e400380320052007c0768054009e015c065810c026c002000000a201860314018002f0188041802a805801ae036408380cc⟩, ⟨0x1a6c07903801720a903e01c80c2058,64,0x2320158089011e01fc0224034001b0120021008780e50118007808280d501ac033406a0042022a010c0150079000e028404f005c0220016c09c8074024a01d807000a0024603e001a80320052007c076810c0010000005100c3018a015002780570196015402c00d701b200c001780c4020c041c0660136⟩, ⟨0x37ae07301e00e0048014,3,0x940270094⟩, ⟨0x6eaf4d80f207003701720a904882040f807203801800ac054,38,0x9c00560140018c04880fe00e4006c034801e020a035406b00cd005e031008300d4019601d8070005500ae035c02c01070144030c06280d901980108021808a01260230072809e⟩, ⟨0xd1f09984961fc08003fc1fa0f407883a01b80bc05802a4122087,3,0x27006c0119⟩, ⟨0xdd5ed43647a3e133092c1fa0f807a03c81d40e006e03641780b0054826012208704081c80e0041,9,0x13d023002800318091022602380508093⟩, ⟨0x6bcb58da3e08e04001fa0f407903a01ca0dc06d032418c0ba05802a414809f04e026c12208703e00f0040014,4,0x15c03400900022⟩, ⟨0x6eaf4d80f207003701720a904f825812208103e01c80e006002b012003a00c,58,0x910104010e0388071813f0146021403200db00ce0424038807b00e404f8009013c01aa032406b00cd01a8032c018007601c0015c004000001e40430021004301520318055003501420228049808c013c01f001880e50144030c062802f0188041802a805801ae036408380cc⟩, ⟨0x69b01e40e005c82a40f8058,55,0x1ac034802500e400ac087803d00be01300a0013a01ca0230066807601c003e00048115000400b8015003900f2001c09c813b006a00c8014801f009e015c065805500b0035c002000f01da00c008601360010000005100c3018a0364066002f018804180838054⟩, ⟨0x34d80f207002e4152058,44,0xe4043c0348062007000dc0a0813b0272001c01a8032005400a4002001f001e03b4086013601ca023002a00cd006001d80700055009e015c06b80580196002000000a20186031406c80cc005e03100830107⟩, ⟨0xd90e9b01e40e105c82a412208103e81c80ba04c,29,0xa70222030406f008400cc018003100780142039404600cd01a8032c02a805801ae01080218114020c041c05480a20186031406c80cc⟩, ⟨0x6eaf4d80f205c82a40fa058,59,0x40805d80b5018e034402d00a00094010001f803b028601d00348036006e001c05500c6006400e409d802a005200b800200a90228010800f800f022a03e0076810c00860150018007601c0013c02b80cb0010000005100c3018a00bc06201060284016402a805801ae036408380cc⟩, ⟨0x6f5f7559d007c030013008003e81740b004101c00dc040005,23,0x1d004c8069013000dc0128032005600a801480040080007c00780f801da01d807000d9001000bc0830059⟩, ⟨0x43008003c81d00b405802a00e006e012,5,0x1d00a0025402980fc⟩, ⟨0x19a210c830013008003a016008203c01c00dc040005,6,0x2000f025403b0004002f⟩, ⟨0x30010005802080f0070037010007c032014,6,0x7480f6003e0100014803a⟩, ⟨0x43008003e81e40b405802a00e006e012,2,0xa30098⟩, ⟨0x6f5b4d811907902e415208003e81600a804c,53,0xe1013e0444043009a002e0300047808800ce04380850099029202a408a004c009a006001f803e003203dc07600eb01ca023000f010500a80334018002f0188041803b00df01c0028806180c5009e015c065814200b2015402c00d701b2041c0660144⟩, ⟨0xd3603c81720a904001f40ba058,40,0x28e052404c009900e801a4015001f029400d801b80320290051400f010500a80334018007601c0013c02b80cb0010000005100c3018a00bc062010600b2015402c00d701b2041c0660144⟩, ⟨0x1af2d4d69b02300f107082e4152058,31,0x37403880a5005402a408a004200c8007c08a8009008601500180055009e015c06b80580196002000000a20186031406c80cc005e03100830107⟩, ⟨0x1a6c08003c81e20e105c82a40f4031,24,0x136037805300a7022203040548114003000680268105020c0350065805500b0035c08380a20186031406c80cc⟩, ⟨0x69b01e40b905481f40ba058,53,0x14000c002801900440074012c01e814d01ee03ac075014c010c023c0848074021c042804c807700c0018803c00a1029603940460054019a00c001780c4020c01d806f80e0009e015c06580000144030c062814200b2015402c00d701b2041c0660144⟩, ⟨0xd1f674049611c02e010407e03c01b8080028005,6,0x880060064011001d004b⟩, ⟨0x347d9a20c804701a00b0050024411008702e00f0040014,8,0x17400cc06800110156005805b80b4⟩, ⟨0x1a6c08c83c81e20e105c82a40b803c,36,0x14204440200150018202a408a00180034013401e814f01ee03b807580e8020a01500180055009e015c06b80580196002000000a20186031406c80cc005e03100830107⟩, ⟨0x69b01e40f105c82a40fa058,50,0x20803b01700284081810d01ee044408080ff01e002dc00880aa006400e40148002018202a408a0042003e003c08a815101ca010c02a0030009e015c06580080000028806180c5005e0310083014200b2015402c00d701b2041c066014e⟩, ⟨0x3755b7b07c03c80fa075,3,0x23c04c0094⟩, ⟨0xcd1047413007402e01680b003c01c00dc040005,16,0x9c006c012002800540010002801f001e03a407880ef003c0414004002f⟩, ⟨0x369c073,4,0xfc04380418080⟩, ⟨0x1baad3603e01e40f006002600fa07002e0160070037,38,0x13000b028c047c07a8147008001880478155029e05500a98086010e0394046001e020a00c003b005701be038000400000144030c062802f020c016402a805801ae0364083810b⟩, ⟨0x34d80f205c82a40fa058,37,0x2001e004407480ee006403d807a8148007c0180026015602a405380a2005900a803340180055009e015c06b80580196002000000a20186031406c80cc005e03100830107⟩, ⟨0x347d9d008e030013005c02c010407803801b80c0040005,14,0x1900110052000800f800f01d203d801e814f01b200200178106⟩, ⟨0xd3603c81720a903881700b003c,61,0xbb0204031c05a809f01a202a8063009a009400e402f804b00b400a401700a902280108044003c007c00f400f8115012803dc074815401e003bc079015801ca02300218054019a00c003b00df01c0013c02b80cb0010000005100c3018a00bc06201060284013002a805801ae036408380cc⟩, ⟨0x334411d06002600ba05a02c010407803801b80c0040005,19,0x740358094004800ac0150004007a007c00780f701d203c407800ef003c0414004002f⟩, ⟨0x6bcb5359a210e846014c098047022010e05802080e006e020,12,0x16201c4006002a005c019000f800900020020000002f⟩, ⟨0x1baad3605001e40b905481c40b003c,71,0x19806f004700ac034c00980fd013e03a007380ed02b602f005a80a90228010804d011d0110042403a010e02140318003000a0158034404c803200720104022004a00be00e8025805a007800f801e80e50118010c02a00cd01a800c001780c4020c01d806f80e0009e015c06580000144030c062814202ae013002a805801ae036408380cc⟩, ⟨0xdd569b347c2090bc03e01e40da050027012409104702200f807103001740b4056024010407803801b80c005c028012005c02800c,31,0x178038010a0212019001600890162008c04900c200d601b003780650018011c05a801301a20104022004a01ca02300008000014403e4021002e⟩, ⟨0x6eab5e9ac7d36050410007903881680b003801b8080032014,8,0xfe047c016809701f6007c07480f6⟩, ⟨0x44221d07e83d01e40ea06d032418e0ad0548290124087,8,0x190034806d00ce01c4030805900b1⟩, ⟨0x6eab643a6c10e85041e40b905682a40e2058,64,0x184037006e80a8019400300af8101020002dc05f00640212057804e805f024e0264045808c01920358066800102ae01d407200e500ec038007c000900aa01080218114028402a401700aa007200a400f8030001001500178106009e015c065811501d203d8062000000b0035c08380a20186031406c80cc⟩, ⟨0x1baad3608741e40b905481c40b003c,73,0xa401c4019c05f00af01ba0048032015b00e200700848074021c04280b000e5003c04140ad00f7008400c8022804602ba02a80630039005200a80020002001e02a408a001f022a0024074803001f603d807a815c02b201300ab807d0284002000000a2005e0310083004f0196015406180c501c001d806680540086042002b80d700b003640660107⟩, ⟨0xdd569b01e40b905481c40b003c,60,0x2bc01c0030810900ac0258032009b017c037805b00b7014e03fc0b080aa007200a801480a90228010800f8115001203a407e80f601e8057003a80e401ca02300218054019a0350018007601c00154027805701ae016006580080000028806180c501b2033001780c4020c041c0a10157⟩, ⟨0x69b01e40b905481c40b003c,47,0x1a800e004800d6005401280440276017c015804b00540010001003e007a007c00780f801da04300b10159003c041402a003000ec013c02b80cb0010000005100c3018a00bc062010602ae013002a805801ae036408380cc⟩]
def os : List (Nat × Nat) := [(299,0x369db21d7903241800b0054827c11c08804382000f207402c010407803801b8090040019), (300,0x3753b7cd90ebcb535a6c05c82c015209f04702201000790390160078009), (301,0x3753b7cd90ebcb535a6c05c82c015209f047022010007c03c81c80b003c), (302,0x3753a6c08c84001e40f107402e415209103f01f00b001d), (303,0xdd569b01e40e005c82a40f8058), (304,0x37540f807002040fa041), (305,0x3755b21d3603c81c00b905481800b001d), (306,0xd1f046418008002e01040780380100074028005), (307,0x6f5b755b7cd90e9b02300b905481840b001d), (308,0x1baad90e9b01e40e005c82a40b001d), (309,0xdd569b01e40e005c82a40b001d), (310,0x6eab4d80f207002e4152058), (311,0x35e7a6c07c03801b407d03a81740b401d), (312,0x36fdaf3d1f09984960ff07e83e01e80f207503801b80da05e02c0152098048821c0f40700300168082019), (313,0x69b01e40e005c82a4100058), (314,0x1a6c07903801720a903e01c80c2058), (315,0x37ae07301e00e0048014), (316,0x6eaf4d80f207003701720a904882040f807203801800ac054), (317,0xd1f09984961fc08003fc1fa0f407883a01b80bc05802a4122087), (318,0xdd5ed43647a3e133092c1fa0f807a03c81d40e006e03641780b0054826012208704081c80e0041), (319,0x6bcb58da3e08e04001fa0f407903a01ca0dc06d032418c0ba05802a414809f04e026c12208703e00f0040014), (320,0x6eaf4d80f207003701720a904f825812208103e01c80e006002b012003a00c), (321,0x69b01e40e005c82a40f8058), (322,0x34d80f207002e4152058), (323,0xd90e9b01e40e105c82a412208103e81c80ba04c), (324,0x6eaf4d80f205c82a40fa058), (325,0x6f5f7559d007c030013008003e81740b004101c00dc040005), (326,0x43008003c81d00b405802a00e006e012), (327,0x19a210c830013008003a016008203c01c00dc040005), (328,0x30010005802080f0070037010007c032014), (329,0x43008003e81e40b405802a00e006e012), (330,0x6f5b4d811907902e415208003e81600a804c), (331,0xd3603c81720a904001f40ba058), (332,0x1af2d4d69b02300f107082e4152058), (333,0x1a6c08003c81e20e105c82a40f4031), (334,0x69b01e40b905481f40ba058), (335,0xd1f674049611c02e010407e03c01b8080028005), (336,0x347d9a20c804701a00b0050024411008702e00f0040014), (337,0x1a6c08c83c81e20e105c82a40b803c), (338,0x69b01e40f105c82a40fa058), (339,0x3755b7b07c03c80fa075), (340,0xcd1047413007402e01680b003c01c00dc040005), (341,0x369c073), (342,0x1baad3603e01e40f006002600fa07002e0160070037), (343,0x34d80f205c82a40fa058), (344,0x347d9d008e030013005c02c010407803801b80c0040005), (345,0xd3603c81720a903881700b003c), (346,0x334411d06002600ba05a02c010407803801b80c0040005), (347,0x6bcb5359a210e846014c098047022010e05802080e006e020), (348,0x1baad3605001e40b905481c40b003c), (349,0xdd569b347c2090bc03e01e40da050027012409104702200f807103001740b4056024010407803801b80c005c028012005c02800c), (350,0x6eab5e9ac7d36050410007903881680b003801b8080032014), (351,0x44221d07e83d01e40ea06d032418e0ad0548290124087), (352,0x6eab643a6c10e85041e40b905682a40e2058), (353,0x1baad3608741e40b905481c40b003c), (354,0xdd569b01e40b905481c40b003c), (355,0x69b01e40b905481c40b003c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 299 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x1fa8fc07de3ea1f40f3c78a3ac1d40e9874239c1cc0df463e3141828ba85c62de16e8b4059a29d14d0a645282901478a3051628514109fc4ea274139096046e234118875c3521a60d2068433c13509a04b81ae0d505a829014207f03c815809004502200f804001e else 0x405a000fe47dc3ec1efcf607af3d61e80f247913c69e2cece7603ae9d70eb675a3ac1d1ce847383679b10d8468f31c18dcc6c63531a18ccc5e62e3169814bd25e02e49710b805bd2d796b0b1e58d2be159ca9e53b28f1468a2c4ff27e93a49ca4d926592809063f8) else (if page<3 then 0x529a94940ca04500a7853909784b3a5992ca9634b125652ac9554a6252927a91c48ca46120e8ff47b23d11e48f047523611868c045fa2f11768aa451227113288d44221f50f887b43b21d50e2870437a1950c8859425a125090846421a10508083e4162071028813 else (if page<4 then 0x7453981cbce5c72cb8fdc4edf36f8b7bdbdcded6f036fdb7cdbd6ddb6e9b64db16d836bdb5cdad6d635f9ae0d676a43509a7cd2768fb361958caa64c31e98c6c44620b0d5860c185f5af49784bbb5d62ea174cba55d1ae096d8b5659cac355d8ad1534a9754b2a55 else 0x5056829412a0750368194059fecfee7ed3f59f94fb67d53e99f44f9e7c73e29e64eea6cf2fd86142d20ab03a7f6bf25f88f847c1bdbded6f627b03d69eb0f2b75dba9dd18e8b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3973 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3973 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3973 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3973 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 13, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3973 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 269) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg269 : ∀ k : Fin 3, 3973 ≤ seedRef (269+k.val) ∧ seedRef (269+k.val) < 4104 ∧ seedMask (269+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (269+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 269 ≤ i) (hi : i < 272) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg269 ⟨i-269,by omega⟩
  rw [show 269+(i-269)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 3973+(i-3973)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-3973) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg272 : ∀ k : Fin 2, 4104 ≤ seedRef (272+k.val) ∧ seedRef (272+k.val) < 4257 ∧ seedMask (272+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (272+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 272 ≤ i) (hi : i < 274) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg272 ⟨i-272,by omega⟩
  rw [show 272+(i-272)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg274 : ∀ k : Fin 2, 4257 ≤ seedRef (274+k.val) ∧ seedRef (274+k.val) < 4340 ∧ seedMask (274+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (274+k.val)-4257) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 274 ≤ i) (hi : i < 276) : 4257 ≤ seedRef (i) ∧ seedRef (i) < 4340 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4257) := by
  have h := origin3Pg274 ⟨i-274,by omega⟩
  rw [show 274+(i-274)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4257 ≤ i) (hi : i < 4340) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4257) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4257+(i-4257)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4257) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg276 : ∀ k : Fin 1, 4806 ≤ seedRef (276+k.val) ∧ seedRef (276+k.val) < 4868 ∧ seedMask (276+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (276+k.val)-4806) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 276 ≤ i) (hi : i < 277) : 4806 ≤ seedRef (i) ∧ seedRef (i) < 4868 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-4806) := by
  have h := origin11Pg276 ⟨i-276,by omega⟩
  rw [show 276+(i-276)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 4806 ≤ i) (hi : i < 4868) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh11) (i-4806) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 4806+(i-4806)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt11 (i-4806) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg277 : ∀ k : Fin 2, 4918 ≤ seedRef (277+k.val) ∧ seedRef (277+k.val) < 5055 ∧ seedMask (277+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (277+k.val)-4918) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 277 ≤ i) (hi : i < 279) : 4918 ≤ seedRef (i) ∧ seedRef (i) < 5055 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-4918) := by
  have h := origin13Pg277 ⟨i-277,by omega⟩
  rw [show 277+(i-277)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 4918 ≤ i) (hi : i < 5055) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh13) (i-4918) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 4918+(i-4918)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt13 (i-4918) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg279 : ∀ k : Fin 20, 5055 ≤ seedRef (279+k.val) ∧ seedRef (279+k.val) < 5142 ∧ seedMask (279+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (279+k.val)-5055) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 279 ≤ i) (hi : i < 299) : 5055 ≤ seedRef (i) ∧ seedRef (i) < 5142 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh14) (seedRef (i)-5055) := by
  have h := origin14Pg279 ⟨i-279,by omega⟩
  rw [show 279+(i-279)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 5055 ≤ i) (hi : i < 5142) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State14) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh14) (i-5055) := by
  simpa only [show 5055+(i-5055)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt14 (i-5055) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5142, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State14) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs274 : i < 274
  · by_cases hs269 : i < 269
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs272 : i < 272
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
  · by_cases hs277 : i < 277
    · by_cases hs276 : i < 276
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs279 : i < 279
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin14Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh15) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh15]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State15]
  by_cases h : i<5142
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5142 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5142) hj
    change Sat f (wantedMask (i-5142))
    rw [q]
    exact outGood f good _ hj
