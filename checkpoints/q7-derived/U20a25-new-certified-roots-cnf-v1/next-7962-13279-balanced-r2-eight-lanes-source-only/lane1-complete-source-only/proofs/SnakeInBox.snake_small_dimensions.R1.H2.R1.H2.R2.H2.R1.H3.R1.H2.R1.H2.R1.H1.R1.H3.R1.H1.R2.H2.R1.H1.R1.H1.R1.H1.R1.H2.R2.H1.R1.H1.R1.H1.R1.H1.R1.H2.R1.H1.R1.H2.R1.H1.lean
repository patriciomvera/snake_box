import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0x34012005, 0x148044012005, 0x23004100c8058022005, 0x9402dc06e030014805c022005, 0x4ce14008c02000e204101e0064022005, 0x4a007002f0148098022005, 0x4a00700300148098022005, 0x1bd713380e00600290100064028005, 0x6402a005, 0x2500300148098032005, 0x4a006e03001780a4032005, 0x1a6c094010407403701780a4032005, 0xa404a005, 0x4a00d003801800a404c005, 0x46007002000c8058028008, 0x49620508c01c80c203800f8064028008, 0x50416e05501e00e006e0240100064028008, 0x4600b00380100064028008, 0x19a208c0260070037010007c028008, 0x4a00700300148098048008, 0x4a00d00300148098048008, 0x4a00d00380148098048008, 0x4a00d003801800a4048008, 0x12580a4032009, 0x112009, 0x8240d803c01800b404800c, 0x65d8120010, 0x208084032011, 0x19d01258084032011, 0x20808403e011, 0x308104042011, 0xd1f00c4052011, 0x1a400540104062011, 0x3881840a2011, 0x122011, 0x40a07202d01580a8012, 0x32ec013, 0x37afa6c13381d00d004101800a4048014, 0x7a015, 0x12a015, 0x2b80dc032017, 0x5b80fc06e017, 0x99c07e017, 0x19a20cc03601700a004e824410e018, 0x19d012586601b00c105c0258110018, 0x19d012586601b00c105c0258122018, 0x6688130018, 0xce80184042019, 0xd360300042019, 0xe4052019, 0x1af407981840b2019, 0x132019, 0xce8092c03c01c, 0x668813801c, 0x92c03e01d, 0x10407a01d, 0x674013c01e, 0x2080fc06e01f, 0x3f81840be01f, 0x13e01f, 0x14003f81c408203c01c00dc052020, 0xa0020008203e01e00e0060020, 0xa0030008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x19d01258184082021, 0x142021, 0x1b80bc052027, 0x3380dc052027, 0x5b80fc06e027, 0x14e027, 0x69b0150028, 0x1a6c02080e8062029, 0xe406e029, 0x104072029, 0xd3600e805c02c, 0x67f015802c, 0x5e02d, 0x10407a02d, 0x3881b40ca02d, 0x15a02d, 0xd36010407a02e, 0x68f815c02e, 0x2080fc06e02f, 0x3f80fc06e02f, 0x3f81c40de02f, 0x15e02f, 0xa0030010004101f00f0070030, 0x5c010007103701a00a0030, 0x5c010007103701b00d0030, 0x162031, 0xdb03d817c0b805b82c810e036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xbf02000fe071033817807c037, 0x3f810407e037, 0x5f82dc14e037, 0x99816e037, 0x1a6c06002e808003a, 0xd3668fc17403a, 0x10407a03b, 0x674049603b, 0x1f408203d, 0xea03d, 0x17a03d, 0x4081fc08203f, 0x17e03f, 0x2000f607503041780ba05b82c8132094048822810e040, 0x1a6c0cc84001820b80570280122040, 0xd360284132040, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0x494040, 0x4081fc0c2041, 0x4081f40e2041, 0x6082fc142041, 0x6082fc17a041, 0x80830417e041, 0x92c182041, 0x6a68190048, 0x6b1819804c, 0x3e81c40da04d, 0x1a2051, 0xd916bd41b405a, 0x674049605b, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xd9103cc1c0060, 0x998494060, 0x36a1b2107303900cc064, 0x3e81c40da065, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36fdb4f07803a80e006a, 0x36460f807501e00e406a, 0xdbf6d441d406a, 0x34d806b, 0x1e2071, 0x6ea3642072, 0x1e6073, 0xdd56c841f0078, 0x6dfc1f0078, 0xdd587f02000f307882f015a07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0x6683200da06802c015a0a004d8244110087, 0x45a0f107403601920b00500244110087, 0x33a024b0c8034019a0b00500244110087, 0x4c8244112087, 0x648244112087, 0x25c112087, 0x648264112087, 0x29c112087, 0x10e86401d40ba05b82c014e0a004e824411c087, 0x4f824411e087, 0x57824411e087, 0x25c11e087, 0x29c11e087, 0x31c11e087, 0x6601b00b80500264128087, 0x5b826412e087, 0x29c12e087, 0x31c12e087, 0x6601b00c905b8280132087, 0x5b82a414e087, 0x5b82bc14e087, 0x31c14e087, 0x6401600a00488238118088, 0x10e02c01580a004e024411c088, 0x6401a00b0050024411c088, 0x6601b00b804c8258128088, 0x10007c83cc1b00b8050026412c088, 0x3300d8050026412c088, 0x8901d40c105f82dc15808a, 0x43a0ea06082f415c08a, 0x34d808b, 0x6701b80bc050027412808c, 0x56827412208d, 0x4e826c12a08d, 0x6801c00c00508278138090, 0x6c01e00b105702b0150090, 0x50827c132091, 0xce80284132091, 0x19d01258304142091, 0x688334192091, 0x708344192091, 0x788344192091, 0x1e6093, 0x6601b00b8050026412c094, 0x8841e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x274132095, 0x508274136095, 0x17a095, 0xdb03d817c0b805b82c814c096, 0xce80384142099, 0x2e416e099, 0x49609a, 0x3340da05d027813809b, 0x6e82f413a09b, 0x5f828413e09b, 0x6f82fc13e09b, 0x6681c20da06082e814209b, 0x92c13e09d, 0x30417a09d, 0x6f81fc0c005f82e815c09e, 0x5f82dc15e09f, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x12587002000c105f02f01700a0, 0x22107202b01500a5, 0x22507202b01500a5, 0x3b415a0a5, 0x68f815c0ac, 0x15e0ad, 0x3b41620ad, 0x30417a0ad, 0x2fc1620af, 0x7883041620af, 0x6082fc16e0af, 0x1e60b3, 0x4ce0b6, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7e01fa0f907b03601820b8, 0x7e01f20f607a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x67404960bb, 0x7f02000fd07d03d01d80bc, 0x4940c0, 0x8083e41c20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x7c83c41d20c9, 0x7701f80e006e83681a80cc, 0x1e60d5, 0x1e60db, 0x9984940e0, 0x8083fc1f20e1, 0x8083fc1fa0e1, 0x1e60e5, 0x1e60e7, 0x8083e41e20e9, 0x6eab6460ea, 0x34d80eb, 0x8083f41f20f1, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6c8b58e0f3, 0x6d3b6420f3, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x408129, 0x41a129, 0x422129, 0x428129, 0x37ae129, 0x408141, 0x410141, 0x418141, 0x37ae141, 0x418171, 0x40a17f, 0x448191, 0x452191, 0x45a191, 0x462191, 0x438199, 0x440199, 0x450199, 0x45a199, 0x462199, 0x43a19b, 0x44819b, 0x46219b, 0x44219d, 0x4621a1, 0x4621b1, 0x43a1b7, 0x4581b7, 0x4621b7, 0x43a1bf, 0x4381c1, 0x4401c1, 0x4481c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x4601c5, 0x44a1c9, 0x4521c9, 0x4601c9, 0x4421dd, 0x45a1e1, 0x4601e1, 0x4521e9, 0x4601e9, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x4421fd, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x34d9a41, 0x358da9b, 0x3755b7f, 0x37adbab, 0x4620da06c02e81700a004d8264110087, 0x1b607b03041700b7059029813e087, 0x36400f3, 0xe407101e60e806c032418c088, 0x19d01258104042011, 0x668823003700f8064022005, 0x69b01e60d805482980f0048, 0x34d821c07983c01b00c805c02a00f0048, 0x1b5007981c40d2029, 0xd9169b04cc24b0f00668252100079836018209801c0090022008, 0xd1f03c41820b1, 0x7c83d81e80e806d03601740a004d8264110087, 0x34d9a3e0a003fc1e20e806c03241800a6050024410e04101c00c005c020, 0x1a6c0a0030010004101c00dc060020, 0xd1f0304162091, 0x34d81e808083cc1b00c806082e815009b04c82440f0048, 0x69b04cc24b079836015009904881e0090040, 0x1a6c03880e8062029, 0x69b02020f306081e00e0060, 0x34d810007c83cc1b00c105d0280122040, 0x1b23d3603cc1b00ba05002440f004001d00e0052008, 0x1a6c07c03cc0f007101c00c0052008, 0x69b02020f307083040f0070, 0x358da6c0fe04001e60e106082600c204101d00a402200d, 0xcd108541c209804801840700300100030010005, 0x2210c803901a00a80528280122088, 0x69b04cc0f306c02980f0048, 0x37afa6c13389280f007203801200600290120080028008, 0xd3609281e60d805302440f0048, 0x69b04ce0f306c03041500a603c0104032011, 0xd3609281e60d8053027c0f0048, 0xdd506dc1e60ea06c030416e09904381e0090041, 0x1a6c12506dc1e60d805301e0090020, 0x34d826712504001fc0f807982f01740a8050027813207802400c0040008]
def ts : List Step := [⟨0xd3609281e60d805301e0090020,57,0x3d02b804300490140007003e001b00fe018600a009f00c000ee045c04d8137015e039c0b100e401c601d403a0073018c058407c808b01f603f0070000d009201740710002008e0000010813d014800bc0af001b02ba04e40750070028e04e809d8094017e03840ad815f⟩, ⟨0x69b04940f306c02980f0048,10,0xf01630072057c00d815d00e004e409d013b⟩, ⟨0xd3604001e60d8053028013a09904881e00c0048,37,0xc10196056803e80bd00ee04f803f80fe010c02bc07c8088011603d407d80e0028e0450097814101d004ec0648164019003c40880115016002600520094017e03840ad80c3⟩, ⟨0x3757a6c13387e037c10107983601800bf05d02e013c0780300104060029,29,0x7f010c03d007300d10106024002b002600cc0144033802700ae04300a000f90110022c07d80fc001a000004a00bf009201740350093⟩, ⟨0x1a6c079836014c09e03c0120082021,54,0x5680bd01ba027c03b80d1027c03cc03f80fe011803e00b30165019403e40a18048008e051c0328041026e050407400c901e204600908110022a031808f01130160026000d81450272010806400a4005e00c403b0164027404ec04a00bf01c2056c07e00e0⟩, ⟨0x1b210fc05041ec0f406c02e00f003801800a404c005,8,0x1060398007008c020a0500085810c⟩, ⟨0xd3603cc1b00a603c0120082021,63,0x2f403b807e027c01fc07f0086015e024c02b8168008600e0029003501a4033401e016700d4031808f0137025e044c0a080b00148032004c001b005e05140208031008403e404401390274022c07880fb01f803800000094017e050c070804900ba056c064806301d001d80240047028e01940b2013b⟩, ⟨0x1a6cd1f03e01e60d8064830016e0a604c81e008203f01b80c0052020,32,0x108053405c81490106006c01c800e000e024801d0053008a01a409c813a0276022c0000094017e021c046808801f204200a7010c028002300a18049⟩, ⟨0x34d80f807983601700a604c81e0090041,55,0x4e008a008e015c02100618149006c01300130066007001380340067004e00fc0b500930136053803b810c027c050007f00870118021804680f9011004e80458143001a0000024805d0278018c07400760090011c0a3806502c804ec0b480a4012802fc070815b⟩, ⟨0x8003e41e60d805e02e015a09904b02500f803801800a404c024,20,0x210023c00a00e90032036005701380184045c099813701ce03ec07e00fd01c002280a1808b⟩, ⟨0x69b33f80f907983601800b804c825808203d01b80c0052020,36,0x2920214043800e01f404fc082808f0280042c086014e012605b006180360098010c0330038009c014403400f9011004e809d80ff0114050c045800d0000025005f8049⟩, ⟨0x34d81f80a083e41e60d806482e00f003c01d00dc060029,33,0x1a009e00040258081010a005c021804401dc020c0b400e601ea03d807d80fc01fe050c0068000012802fc024810a020a042c043813f0280043004400f9⟩, ⟨0x34d814107983601700a604c81e0090041,44,0x16e033006200c70174031805701410238048008b813702dc026c03b813e01fc03e00a0010c01f203c407e00e0019205b40b580a4012802fc0708169009001d809e006300ca03a00b2013b00ba056c0238147⟩, ⟨0x1a6c07983601700a604c81e0090041,32,0x24004dc06300e700d4024c01f814e02de05b40b580a401f603f00700094017e0384024805d02b604f003180e800ec0120023814700ca059009d8169⟩, ⟨0x14105b81c80b403c01c00dc04802000c8050024008,7,0xa40078024020000440858109⟩, ⟨0x13380fc0600290100064010005,10,0x8301010014003c022802b01c2012402e8009⟩, ⟨0x6002dc0e405a02080f807803801b80c004802000c8050024008,2,0x1f8171⟩, ⟨0xd36099c4960f304c0104052020,28,0x204004c0838035001800e0028817302e4002400c002f004a04e409d008b001a000004a00bf01c2012402e807c00ec0120032813b⟩, ⟨0x69b01e60d805301e0090041,9,0x170019005d00b48047028e03840ad8164⟩, ⟨0x34d8128079836014c09903c012006002f,59,0x21005f0149012a021c0a8011002300234098806c022a044c0a60141005c053c00c808300360050007000701f2022009c813a011603c407d80fc02860034000004901920388031003400da05d40520094017e038402b0043008e051c02e815b0098013409e006300ca03a00b2013b⟩, ⟨0x1a6c079836014c09903c012006002f,66,0x2f00810076020801c805400b201540a1008f012201fc042811e01d803b4075809301dc020c08980af0298029c04d8077027c03f8043808c01f004fc086810e02800414082010802ec03e404400f101ea03d807d80fc01c003fc04501430116017406480e200c403a00328164027601b40ba80a4012802fc070815b⟩, ⟨0xd3603cc1b00be05302640f0048,28,0xdc052c06281480146029c0910116023c047c06300fc01c0051c03180e200c403a00328164027601b40ba80a4012802fc070815b⟩, ⟨0x69b01e60d805302640f0048,64,0x1d8021007780be017805400ad00b402600440060812d0236055c08a811400d602d404c002c0186006c01b0152004000dc0bb80dc0072014806c80d301be05e0036803401f202cc0440139027403c004580f101ea03ec07e00e0012802fc0a18047028e032403180e200c405d4074006502c804ec070815b⟩, ⟨0x34d81f809403cc1e00d805c01e007403701780a4032008,18,0x7300840106054800b000b008603e4044008b01f603f00a1800d0000025005f8049⟩, ⟨0x7203881c00db04a01e60d8064830417c0bc05b829814008702000e0052008,13,0x83002e051002d00a6013401b806300fc01c0003400000e2⟩, ⟨0xd3668f83f01c009403cc1b00c105e02e014009803c010007403701780a403e008,26,0x818013028000c0046015301cc01bc041814b011200580bd004301f603f00a1800d00920024017813a0276000004a00bf⟩, ⟨0x69b347c1f80e004a01e60d806082f016e0a004c01e008003a01b80a403e008,23,0x2100ab00e60106005c06f005a00dc037c029017c01f2022004580fb01f8050c0068000012802fc02480e2⟩, ⟨0x68fb2ec1c109403cc1b00c906082dc15e0a8053028013a09b04380e0052008,32,0x3602ac010005a002e020c0a200b6014c026805000c1018c035c06f80da01ea03ec07e00e0001a000007100d0024604780910128025404900888125⟩, ⟨0x1a6cd1f07e02500f306c03241820b7054029814009d04d82600f004001d00dc03e008,25,0x960132020c00d814b002c00180bd004300a405f8092817d027200340000094017e012402380e2005e04e809d80d0⟩, ⟨0xd3668f82500f306c03241820b7054029814009d04d82600f004001d00dc03e008,39,0x2880558144016a0264041801b00b40058003000b0086014805880df02f604ac09381260240044809a0135026604dc0bf80f9016604e40068000012802fc0248047005e04e809d80d0⟩, ⟨0x34d824b07983601920b7054029814009803c010006e01f,35,0x3ac0aa007f003600400a3008c01f004080a00107020804200c00036006e03e409c808b02860124064806300c403a00328018008e0024017813a0276000004a00bf⟩, ⟨0xd3607e02520f306c030417007802d00e0032008,23,0x48019803000fe03ac073807b011803e00810140020e042007c813b01e203ec07e01430012000004a00bf⟩, ⟨0x1a6cd1f08702500f907983601920b805002700f003a01b80a4032008,24,0x158026404f80da00360148010005a02f4005c077008301cc04e409d013b01f603f00068000012802fc0248132⟩, ⟨0xd1f08701920c105f02e014009f04e024410e040,7,0x37003700ac013c02640a78122⟩, ⟨0xd36099c4960f306c03241500a605002600f0040,38,0x4001d0040006c0c201400118060c0c10132023c050806980cf0072060409c80fc01c0050c024805d00f8018c071006201d001940708018008e0024017813a0276000004a00bf⟩, ⟨0x34d81f807c83cc1b00c105c01e00b403801800a4032008,10,0x41801701cc060807d80fc001a000004a00bf⟩, ⟨0x69b04ce24b07983601820a80530284130078,50,0x25800b00a0041806b01010182004c06200d0007203280a1011a024004cc09b8186011805000040020003602ec021013901e203d407d80fc01c0050c024805d019201f0031806501d003880708018008e0024017813a0276000004a00bf⟩, ⟨0x34d80f306c02980f0048,38,0x2000f003a00800840103003605000aa80f801fc04f803b8185030e002400c002f02f201880ba806301d001940b2004901c201740ad8047028e03e409c813a0276000004a00bf⟩, ⟨0x8941e60e806c032418c088,3,0x5100950128⟩, ⟨0x34d824b09403cc1b00c105b81e0090019,47,0x32806980b500dc02ac0920119021e062403b813e01fc055405d801b010601680030016001404e409d00f1008c0284055009c001a000007100c900ec014806e00d900c60194074013b0152006001900470150025005f8188⟩, ⟨0xd36092c3f20f306082dc14e091,26,0x6980ca00dc02740a780bb01f203c405080e2019201d806e00d900c60194074013b0152025005f8132022404680930137⟩, ⟨0x1a6c12583cc1b00c105b81e0090019,52,0xba01800a500d5019c03ac03f80330024007400d818b00f604b8093011a011803e009b0137020405000c10107021006280190009003000d007c8139027403c40a1800d008e02a000000e2019201f006e00d900c60194074013b0152062004a00bf⟩, ⟨0x34d824b0c804a41e60d806082e013209604401e005e029,53,0x14f012e006c03c002200f401e402c005900aa054803f8091010a023c07580ed012603dc04180e5015e053007f008c01f004fc0868140020a042007c8088027204e807d80fc01fe02280a1808b00c6019409b814101d004ec064806d00ec025005f80f1⟩, ⟨0x1a6c12583cc1b00c105b82440f0048,27,0x18002e806e02a2053c05400dc01b2018c03280e8015201b4017813a00ec049408b002d0318038809d809c014a062004a00bf⟩, ⟨0xd36092c1e60d806082dc0f0048,50,0x9f00fe00ee02180a2014c010600540100002003606380c68110025804a408a814100da00b4017818c00a4018c03b00e800ca032407c8088027204e809d808b01e203ec07e00460154027005280a9001a011c05401880000025005f80e2⟩, ⟨0x37ac14007983a81b00c105b8280132096044021c0f004802080e0060011,22,0xf804000be01fc047809100b603ac07600ed00ea02bc0b000fc01c0022804580e201f002300a00143⟩, ⟨0x6f5b75214008083e418204101f00e0060020,5,0x66011e00f80760093⟩, ⟨0xdeb69b028011807c83cc1b00c9063030417c0b705702a014008802080dc032011,48,0xa01c8033008f01d2036c05c008501dc051006a012b0270049c0590126023a04d40998132026e039c0c8802a00c203e4059808801f603f007e80ff0114050c04580e20094011c0118021027a04fc0a000030000025005f801c⟩, ⟨0xdeb69b049414008c03e41e60d806483181820be05b82b81500a004b0220032011,13,0xe7026403ac08f00f200b801740c900fb01f803800710070⟩, ⟨0x1a6c07983601820b705001e0090011,60,0xc8056001f013802b201c409980f201000244073805d01c801d4030006a032600700178190027404ec07d80fc0114022c055009c014a02a407100230204041c08581050118050c03b813e01fc03e00a001080028008409e800d008c0128038018f0004011c05401880000025005f80f9⟩]
def os : List (Nat × Nat) := [(355,0xd3609281e60d805301e0090020), (356,0x69b04940f306c02980f0048), (357,0xd3604001e60d8053028013a09904881e00c0048), (358,0x3757a6c13387e037c10107983601800bf05d02e013c0780300104060029), (359,0x1a6c079836014c09e03c0120082021), (360,0x1b210fc05041ec0f406c02e00f003801800a404c005), (361,0xd3603cc1b00a603c0120082021), (362,0x1a6cd1f03e01e60d8064830016e0a604c81e008203f01b80c0052020), (363,0x34d80f807983601700a604c81e0090041), (364,0x8003e41e60d805e02e015a09904b02500f803801800a404c024), (365,0x69b33f80f907983601800b804c825808203d01b80c0052020), (366,0x34d81f80a083e41e60d806482e00f003c01d00dc060029), (367,0x34d814107983601700a604c81e0090041), (368,0x1a6c07983601700a604c81e0090041), (369,0x14105b81c80b403c01c00dc04802000c8050024008), (370,0x13380fc0600290100064010005), (371,0x6002dc0e405a02080f807803801b80c004802000c8050024008), (372,0xd36099c4960f304c0104052020), (373,0x69b01e60d805301e0090041), (374,0x34d8128079836014c09903c012006002f), (375,0x1a6c079836014c09903c012006002f), (376,0xd3603cc1b00be05302640f0048), (377,0x69b01e60d805302640f0048), (378,0x34d81f809403cc1e00d805c01e007403701780a4032008), (379,0x7203881c00db04a01e60d8064830417c0bc05b829814008702000e0052008), (380,0xd3668f83f01c009403cc1b00c105e02e014009803c010007403701780a403e008), (381,0x69b347c1f80e004a01e60d806082f016e0a004c01e008003a01b80a403e008), (382,0x68fb2ec1c109403cc1b00c906082dc15e0a8053028013a09b04380e0052008), (383,0x1a6cd1f07e02500f306c03241820b7054029814009d04d82600f004001d00dc03e008), (384,0xd3668f82500f306c03241820b7054029814009d04d82600f004001d00dc03e008), (385,0x34d824b07983601920b7054029814009803c010006e01f), (386,0xd3607e02520f306c030417007802d00e0032008), (387,0x1a6cd1f08702500f907983601920b805002700f003a01b80a4032008), (388,0xd1f08701920c105f02e014009f04e024410e040), (389,0xd36099c4960f306c03241500a605002600f0040), (390,0x34d81f807c83cc1b00c105c01e00b403801800a4032008), (391,0x69b04ce24b07983601820a80530284130078), (392,0x34d80f306c02980f0048), (393,0x8941e60e806c032418c088), (394,0x34d824b09403cc1b00c105b81e0090019), (395,0xd36092c3f20f306082dc14e091), (396,0x1a6c12583cc1b00c105b81e0090019), (397,0x34d824b0c804a41e60d806082e013209604401e005e029), (398,0x1a6c12583cc1b00c105b82440f0048), (399,0xd36092c1e60d806082dc0f0048), (400,0x37ac14007983a81b00c105b8280132096044021c0f004802080e0060011), (401,0x6f5b75214008083e418204101f00e0060020), (402,0xdeb69b028011807c83cc1b00c9063030417c0b705702a014008802080dc032011), (403,0xdeb69b049414008c03e41e60d806483181820be05b82b81500a004b0220032011), (404,0x1a6c07983601820b705001e0090011)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 355 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x250127c92e49324891fc8ec45022491148523dc1ec0ed07603ad1ce0e507223901bc0dd46c833e19d0c586042f31738b945ac2c915f0adc5602ae154883c3aa1c20c9864432018f0c205f82fa1790ba03741ae0c4061830015009d04582280fc07603a814009c022 else (if page<2 then 0x48223f51f88c845ba120fe67df3c79d1ce8c74439e1cc4e567183849c20e0870037c1bc4dce6db36c1b50d966b735a1aa4d0267a32d9964ca66483209864bf85fa2f797b0bd65de2ee9764b9e5c72e016dcb5a5aa2cb9604b0057a2b614b0a46513288138099e4a3 else 0x607af8d7c4be05e7af15784bb15d7ad996c0b4b5a22cc9662ae4571ab815aead3566aae956cab25542a95546a9f54a29fd4faa7a53c29dd4eaa6c535a9a54cca64527293547ea2a509283d41ca0b50528153d29e64e5270d36e9a14c7262130897e4bda52526290c)) else (if page<4 then 0x7b73daded0f677b33d8deaef4d7a43d05e6cf22790bc71e0cee574f3a41c80e3f71c38d5c2ae0e6fd37d9be4de96f23789bbedd96d23689b42d896c3b609af4d18686b4319d6ce866a334598ccb865a327d93cc9b64d324d924c7763ab115874c336183075832c15 else (if page<5 then 0x8b445462971488a3450227d12a891448624111f88f447620910287f43f61dd0ce866432e1850bf85f42f21770b985c42de1630b0857c2ae155098844421a10708184041fe0fd07c83dc1d60e90738394146064fda7eb3f55fa8fc07df3ef5f78fba7ccbe5df2cf95 else 0x4c0e6053019804bfe5fb2ec971cafa5752b9955caa254d2a59514a8253f29e94ac9f64f7270929c94a49d24592248f635d19c8cdc66232f169))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4458 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4458 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4458 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4458 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4458 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 1, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4458 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 321) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg321 : ∀ k : Fin 4, 4458 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 4515 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (321+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 325) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg325 : ∀ k : Fin 1, 4515 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 4582 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (325+k.val)-4515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 326) : 4515 ≤ seedRef (i) ∧ seedRef (i) < 4582 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4515) := by
  have h := origin2Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4515 ≤ i) (hi : i < 4582) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4515+(i-4515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg326 : ∀ k : Fin 3, 4631 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 4684 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (326+k.val)-4631) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 329) : 4631 ≤ seedRef (i) ∧ seedRef (i) < 4684 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4631) := by
  have h := origin4Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4631 ≤ i) (hi : i < 4684) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4631) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4631+(i-4631)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4631) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg329 : ∀ k : Fin 6, 4684 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 4738 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (329+k.val)-4684) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 335) : 4684 ≤ seedRef (i) ∧ seedRef (i) < 4738 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4684) := by
  have h := origin5Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4684 ≤ i) (hi : i < 4738) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4684) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4684+(i-4684)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4684) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg335 : ∀ k : Fin 12, 4738 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 4809 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (335+k.val)-4738) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 347) : 4738 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4738) := by
  have h := origin6Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4738 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (i-4738) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4738+(i-4738)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt6 (i-4738) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg347 : ∀ k : Fin 8, 4809 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 4868 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (347+k.val)-4809) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 355) : 4809 ≤ seedRef (i) ∧ seedRef (i) < 4868 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-4809) := by
  have h := origin7Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4809 ≤ i) (hi : i < 4868) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-4809) := by
  simpa only [show 4809+(i-4809)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-4809) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4868, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs326 : i < 326
  · by_cases hs321 : i < 321
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs325 : i < 325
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
  · by_cases hs335 : i < 335
    · by_cases hs329 : i < 329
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
    · by_cases hs347 : i < 347
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State8]
  by_cases h : i<4868
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4868 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4868) hj
    change Sat f (wantedMask (i-4868))
    rw [q]
    exact outGood f good _ hj
