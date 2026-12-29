import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x6f5c49004d02480d4028005, 0x11402a005, 0xd8504601f20d9064807c032005, 0x6f5c0b8035016808003a005, 0x12400d404a005, 0x37ae05502480d405a005, 0xd63053019807102e012405a005, 0x2a812408a005, 0x29006802b8134092005, 0x29006802c0134092005, 0x5200d006502c0140092005, 0xd6305201a20680338160092005, 0xdebe6e810c08103081740a004d0180030010007, 0xdeb821808c02600b0038010007, 0x7c01e007, 0x11c01e007, 0x13c01e007, 0x3380dc04e007, 0x11c04e007, 0x27812408e007, 0x33812408e007, 0xdeb81c40c202d0100038018008, 0x6f5c0a00300100038018008, 0x37ae0e003081700b0050018007c018008, 0x8c016007002000c8058028008, 0x8c02600b002000c8058028008, 0x4a015006801b80a4048008, 0x5200d00580280124088008, 0x5200d0055028012408c008, 0x5200d0058028012408c008, 0x5200d005802a8134092008, 0x5200d006502b8134092008, 0x148070030c0d006002c0134092008, 0x70030c0d006002c013c092008, 0xc30248048014009, 0x66e8032009, 0x35359e80e403e4186009, 0x361400b, 0xb403a00d, 0x13405a00d, 0xcdd03601aa0c3056826405a00d, 0xd0a679c25c0ae03700f804c00e, 0x11e00f, 0x3614013, 0x6f5c0b8035016808003a014, 0x36ce0e003e01840b0055028008003a014, 0x4d016807301e00d4048014, 0x6a682680ba05b02d00e803c01d00b4052014, 0x2a807302e01600aa014, 0x1c80d4032015, 0x2a80d4032015, 0x19805c0280132096044015403a015, 0x12a015, 0x5580e606102c015c03e016, 0xdeb830c0a0030016807c032017, 0x6601700a004c82200b2017, 0x1b67078830c1820b803981840b00550248100074018, 0x8003401860c105c01840ba0550260100074018, 0x1b670e004001860c105c0100074018, 0xcdd026010c018, 0xcc03601700a004c8250110018, 0x23105c02d014009c04c8258110018, 0xcc03601700a004c8258110018, 0x19bacc686601b00b705a8264110018, 0x492018, 0x6f5c10207d02a80b403a019, 0x2a8073030815403a019, 0xcdd0218042019, 0x6c8264112019, 0x6c826412e019, 0x6c82e4132019, 0x1a9acdd00e803c01c, 0xcdd021803c01c, 0xd4d68ff31a24808003801b80ba05c02640c205f026010007401c, 0xcdd663413801c, 0x3e01d, 0x1e80d405a01d, 0xa603300d806502a814009a01d, 0x3535a3f05d027807401e, 0xcdd663413c01e, 0xfc04201f, 0x30817c09e01f, 0x6f5f3740c305002380c001f, 0x1b0a0e705801c00d0065031813e06102e0138092020, 0xb003800c205c02b815409e020, 0xb003800c205e02e01600a0020, 0x36ce16007903800e407103081700b0020, 0x1a9acdd0184074021, 0xd2066343500e805c02c015a0a204400d0050022, 0x3f01f00e406a0330190074022, 0x186023, 0x1a80b4052025, 0x6f5c0ec06e034019c08c026, 0x2000e806082d415a0a90500220080028, 0x19e8054028810c028, 0x4b2028, 0x1e00c30348124074029, 0x4ba02c, 0x1c406202d, 0x10007c830c15009903401800b204f026812407402d, 0x10007c83c41860a804c81a00c0059026812407402d, 0x12c04001d00d0061830415a0a9050026409802d, 0xb803c00e2068033813c09a02d, 0x3881b409a02d, 0x9602000ed07403041700ad054828011002d, 0x25811884001d00c105682a413202d, 0xa804c8258124033819802e, 0x5c01e007103601a009e02f, 0xdebe6e813008602c0140070030, 0xb803c00fa071034019c09e030, 0xd20684c4900e006082f4080034, 0x1b407a02f01700b505682a4128034, 0x30c168034, 0xd20684c168034, 0x4ca034, 0xd4d690016c036, 0x3b819c0ae037, 0xd4d66eb31a1c908003c81d40b805a826408003a, 0xd4d07002000bc05c028008003a, 0x36ce2480cc84001860c105c02b408003a, 0x1b66cf403a810c07103501a409203a, 0xd8507381dc0de065031809c03a, 0xd85033809c03a, 0xdb367a01d408603501980c803a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0xd4d030010c040, 0x66eb31a2480e004001c00c105c026412e040, 0x2480e004001c00c105c0274132040, 0x7002000c105f02e0140040, 0x328154092045, 0x2c815c092047, 0x1bc0ce047, 0x6a68190048, 0x5500e606102c015409a049, 0x1c40a2049, 0x3081640aa049, 0x3081640ae049, 0x6c2b3741d406e034818809d04301840b2049, 0x1c00c303881a40c0049, 0x1ac615009904b024806701c40de04c, 0xe603701a00cd065031011804c, 0x3980ec068030c15a04c, 0x358c1cc078830c15a04c, 0x6b183980ec06e032818804c, 0x6b1819804c, 0x9602e00f003881b80d004d, 0xe703b81a00cf065031811c04e, 0xd6307381bc0d0065031811c04e, 0x6b1819c04e, 0x5c01e007103701b00d0050, 0x6d9c1e007d03881b80d0050, 0x11087582900f9064030c16e09904b82540d0050, 0x4081c40d2051, 0x66030c0e2051, 0x6c281a8054, 0xeb03781b00c304f81840b2055, 0x19ba0cc03201860b804f82200b2055, 0x6c281ac056, 0x510218100058, 0x4081840ba059, 0x1b2059, 0x2040fa05d, 0x1ba05d, 0x1be05f, 0x1b3807203800c8060, 0x6d981d40e607203800d4060, 0x70030c0e6060, 0x6f5c1c00c3050027811c060, 0x36ce0f204081c80e2061, 0xff06182e015e061, 0xdc9ece41cc066, 0x7882040e2069, 0x1d2069, 0x18606b, 0x1da06d, 0x2040fe06f, 0x1de06f, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x2040fa075, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x92045a0d806803241700b00510280132086, 0xdc967a01d4086, 0x186087, 0x3900d80680324186088, 0x11e089, 0x2a4132089, 0x324132089, 0x1a2089, 0x8841b80bc050027412808c, 0x2b413a08d, 0x33415a08d, 0x33c15e08f, 0x1a208f, 0x5a8274132095, 0x6a8274132095, 0x6a82d4132095, 0x37413a095, 0x6b827c132097, 0x37c13e097, 0x492098, 0x6c035419a0c305e028013a099, 0xcdd6634142099, 0x7c8304172099, 0x7c8364172099, 0x3900f106c0324186099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0xcdd663413c09c, 0x6082f415a09d, 0x6e835419a09d, 0x7e837419a09d, 0x7f830417e09f, 0x30c1820a1, 0x1860a3, 0x4b20a8, 0x3900f906c03241860a9, 0x4ba0ac, 0x7e83e41b00d5066830c1820ad, 0x7e83b419a0ad, 0x1820b1, 0x4ca0b4, 0x7e02000f907b03a01aa0b8, 0x1860bb, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x1a60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x36160c3, 0x3900e806c032418c0c4, 0x34419a0c9, 0x34419e0c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x34419e0cd, 0x3c41a20cd, 0x7c83d41b20d5, 0x5420f0, 0xdb383f81f80f2, 0x37ae119, 0x37ae129, 0x37ae12f, 0x37ae135, 0x37ae149, 0x37ae14d, 0x37ae155, 0x37ae157, 0x37ae161, 0x37ae171, 0x45a199, 0x4521a9, 0x4421b5, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4521c9, 0x4601c9, 0x4421cd, 0x4601cd, 0x4521cf, 0x4421d5, 0x43a1d7, 0x4601f9, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x12404001f20d806a830c1820b804c8100074034, 0x8841f20d806a830c16a099, 0x7581fe0d806b830c13e099, 0x7002000fd06182e015a040, 0x6f5c4520f0068030c15c0ad030817c0b8058028013807402d, 0xdeb83e41860b904c01600a003a, 0x30c0e003a, 0x61820408203a, 0xfe07e030c10203a, 0xdeb030c10203a, 0x7c030c10203a, 0xeb03fc1f20d8061812408e007, 0x97018603a, 0x12403f01a80c906181600ae05001d00e4032015, 0x6c830c0d003a, 0x1c106c83241860b801d00e403a019, 0x8743980f706c830c0c203a01c8074032017]
def ts : List Step := [⟨0xe083641860b801d00e403a019,59,0x1c00378071006400d400d012c019a039007c80d4013a010c055805f00f201840468087025604540880108021a042408500ec01da02c008b00ef022e046403f007f01be04a005c81260100048c07e0102024a02bc057012a0142028c06e01220048011005e007d01ca046808d80f0⟩, ⟨0x3800c305c027c10203a,14,0x6d01240106047c06f81280172036c04001230178046808d80f0⟩, ⟨0x1b20c305c00e803a019,46,0x17004200f2023401a009d010e011402300d401a601b4083012d021804b8028004c01d803b80580117023201f803f806300c404a0092812601b60200091809b0254028405180dc0244011005e007d01ca046808d80f0⟩, ⟨0x1b20c305c00e8070019,49,0x590066018404e8087008a0350069801900da016c03f012601f8038805780ae0048011001b804800c6026c095012200c40494083810b00ee035c025812f01dc01f407280df0250036c04001230172028405180bc01b8046808d80f0⟩, ⟨0x1b20c304c80e803e016,28,0x15600d803c808d0140021c06a80d301d803b40580117023201f808d011b01e0039403f8122024c040c09280a1014602f006e012a⟩, ⟨0x7383500d906182e00b804901d00d004001f,35,0x25805f00c100a4029802c805600c2023407380e801dc016c03f00e500fe037c0940104024a038804001230234046c07800af015c026c09500a1014602f006e0122⟩, ⟨0xd906182e0074019,58,0x140093002e036400781290000028000180f501ec021c09900a5018400c801a801a019a04c40980112020e042c0850077006e030c06b8048009604bc07700df00c6018809400b9024c03f009280db0100048c04d812a0142028c06e01220048011005e007d01ca046808d80f0⟩, ⟨0x6c830c074019,12,0x242011c0998125024c026c09500a1014602f006e0122⟩, ⟨0x36418603a,61,0x5500f6029407b809200cc024c0348111011002fc03500ab00be018002c007900c2023404e80a0010e035006a80d301a200f009a00ae015e04a806d8104020402000930125024602e405080a30178039806e00e801d803b4058007d022e046403f011a023603c0072807f0244018806f8128⟩, ⟨0xd506181a40b805802480e8040018,48,0x6a00b401e80bf009201e002f801800f2018404680ae01d802c008b811900fc01fc03180cf01dc0494011802600580224091011c0172010406800800246049805080dc005200f005e013500c401f4072811a023603c006f8128⟩, ⟨0xdd06a830c0b805802480e8040018,40,0x96036000200070000004000f0017026c00a408e00ee01be018c0310128026a010405c81000202049406800800246049805080dc007801f4072811a023602f00118026005803c00448122⟩, ⟨0xdd06181a00b805802480e8040018,66,0x7d80ac01b20480085803900ac012c07b803b0156029c013809700f802b400b8014002a004000000930010021000f801c003c03a807580ed01dc02c005d8117023201f8076007f01be018c031012801720400082012501a0020009181260142037001e007d01ca046808d80bc0046009801600890244027409b80f0⟩, ⟨0x6e830c0b805802480e8040018,45,0x3d006a02fc018807800be015c03c8061011a02b809c009d026e03b007680b0022e046403f007f0244037c09401350082033c07700b90204041009280d00100048c09300a101b800f003e80e50234046c07800bc⟩, ⟨0x6181a40b805802480e8040018,44,0x7a00d405f8031013a01e002f8057026c01e4030808d015c03b007680b0022e046403f007f0244037c09401350082033c07700b90204041009280d00100048c09300a101b800f003e80e50234046c07800bc⟩, ⟨0x6181700b005502480e8040018,54,0x2b004a014e009c0568017002a004000000080108007c07500eb01dc046008b00ef0176045c08c807e01d801fc03180620250010405c810401a002000918126007801f4072811a023604e400f001c027402240910100024a028405e00dc0046009801600f0⟩, ⟨0x30c0b805802480e8040018,44,0x19c035c0258004000e000000800170052047004e813b003c04e806f806300c404a009a8041019e03b805c81000202049406800800246049805080dc007801f4072811a023602f00118026005803c00448122⟩, ⟨0x35419a0c3060827413203a,12,0x19c035c06f8128026a033c03e80e50234046c07800ee⟩, ⟨0x6a830c0d005802480e8040018,64,0xb40030017808f023a0440085012e009a0358025813d0170049006200e001260014001000b0014000000800170052047007300e801dc016c05800df00c601880940135008202e407f80d00100048c093003c00fa039408d011b014a029009e001e003802240910100024a028405e00dc0046009801600f0⟩, ⟨0x30c0d005802480e8040018,46,0x1d00f7014e025c0568014002a000004980080108007c04e813e0038007807500eb0176045c08c807e01d801fc05c8100024a03400400123024c028406e003c00fa039408d011b0178008c013002c01e00224091013c⟩, ⟨0x18605802480e8040018,62,0x680000050000401a809200e400f4034805e022202fc035007800be018003c8061011a02b8057813f014a04f007300e801d802c008b00ef022e046403f007f01be018c0310128026a010406780ee0172049406800800246049805080dc007801f4072811a023602f00118026005803c00448122⟩, ⟨0xc302c0124074018,61,0xb014e00000568127010c049004c00e10162024004880f7022804400498097021204280108022003c00ec04680a800b00500044802301d403ac058002c004c02ec08b811900fc03b003f812201be04a009a80b90200041409280d00100048c09300a101b800f003e80e50234046c07800bc⟩, ⟨0xd00618160074018,33,0x3e0102020803b010f021802f405d00ec01da01fc09a8041019e03b805c80e201a002000918126014203700600087028200f003e80e50234046c07800bc⟩, ⟨0x1c00618204074018,18,0x6b012e010403b803f8041017203400400123024c00f003e80e50234046c07800bc⟩, ⟨0x618160074018,54,0x3a001b00800170071807300d601b002f80dd015e037801280f1020c0438086010b028601a003d809301f403cc07900f4028403000438141020a03f409301250142039806e00e701dc045c08c807e024401880940135008200f003e80e50234046c07800bc⟩, ⟨0xe083441980c305a8204074018,60,0xce02b403d80af014e03cc06900f1013c027c02700cc013a035802580c9018e03a807300e701d602ec08b811900fc03b003f8144021c042c08a010902020414092809c00d0024c0310128024400f401f80c1020c043009a80d00100048c09300cf007802f003e80e50234046c07800ee⟩, ⟨0x2640e403441980c90618204074018,29,0x6c00d601ec06e80fa015e03cc06f00d201e203980738135008200f003e80e5023402f00930105024a01a0049811b01e001880940122⟩, ⟨0x1bd70ea030c13c0950470124074018,17,0xca011802a806b00e601d201fc067803c017801f4072811a023603c00770144⟩, ⟨0xe083781980c8061826412e09504081a00c005702300e802c007,41,0x7a0166004402e800e00ea004805680a7004001d004d00ea01ce03a007580bb017803b003f810a022404500848100024a00940930117023201f8072810e0216024c04e0122010e046808d80f0⟩, ⟨0x7041a20cc0618204074018,50,0x468148010a022c05000cc0196051c0000001010e051803900e3028a00d401f803d00700304063011601de01f803f8122026a010406780ee0288044c085010e02160418086012501a002000918126007801f4072811a0178024c08d80f0⟩, ⟨0x1c1066030c13e0880408180074018,39,0xa40009010a028006600cb02000494049808d00fe048804380ba0292038802080dc0070051001e803f020c043009a80d00100048c09300cf007802f003e80e50234046c07800ee⟩, ⟨0xe083301860880408180074018,76,0x5402c806280b7012e049c00980140000014400e8006002e01c804e802b018e0320055004f01ac052801e8118022c03bc03181140212041807f0100024a009408b811900fc0438085809c0050024c0310128011a048804380ba02920388086004101b803400400123024c033c0770135007801f407280bc0234046c07800b5015202a003f80b001d803ac07500ed⟩, ⟨0x7041980c30408180074018,45,0xb3012a025c04a006400ca037405f80be0296023407380e800fe048803101280288044808580b9020a0494049808701740524071010c0082037006800800246049806780ee026a00f003e80e50178046808d80f0⟩, ⟨0x3820cc0618204074018,50,0x280054001e00440000007002c028802c014c010e02e80a480280126037007380e800fe04880310128026a010406780ee028804300890101020804940128117023201f8087010b01c403400400123024c00f003e80e50234046c07800bc⟩, ⟨0xeb03341860810308124074018,24,0x23c0358092013d01c0028004e808b011403b806f8128026a00f003e80e50288049804001230178046808d80f0⟩, ⟨0x49022d06c03341920c305c02c0140099,4,0x1e402e805e00dc⟩, ⟨0x3820d10618204074018,85,0x20011c029c03000ad006001b804c80b60168038c02680e0023a0470050009d0196026801a809f009201ec07d003f007a02a802980f701f0030406300ed0176037c0318062025005100850106017203fc0800105024a009408b811900fc04380858089015002c007600eb01d402a4046814e0228042403f8122010e053c0a680d0024c038804001230218033c077003c00fa039405e0041026a046808d80f0⟩]
def os : List (Nat × Nat) := [(301,0xe083641860b801d00e403a019), (302,0x3800c305c027c10203a), (303,0x1b20c305c00e803a019), (304,0x1b20c305c00e8070019), (305,0x1b20c304c80e803e016), (306,0x7383500d906182e00b804901d00d004001f), (307,0xd906182e0074019), (308,0x6c830c074019), (309,0x36418603a), (310,0xd506181a40b805802480e8040018), (311,0xdd06a830c0b805802480e8040018), (312,0xdd06181a00b805802480e8040018), (313,0x6e830c0b805802480e8040018), (314,0x6181a40b805802480e8040018), (315,0x6181700b005502480e8040018), (316,0x30c0b805802480e8040018), (317,0x35419a0c3060827413203a), (318,0x6a830c0d005802480e8040018), (319,0x30c0d005802480e8040018), (320,0x18605802480e8040018), (321,0xc302c0124074018), (322,0xd00618160074018), (323,0x1c00618204074018), (324,0x618160074018), (325,0xe083441980c305a8204074018), (326,0x2640e403441980c90618204074018), (327,0x1bd70ea030c13c0950470124074018), (328,0xe083781980c8061826412e09504081a00c005702300e802c007), (329,0x7041a20cc0618204074018), (330,0x1c1066030c13e0880408180074018), (331,0xe083301860880408180074018), (332,0x7041980c30408180074018), (333,0x3820cc0618204074018), (334,0xeb03341860810308124074018), (335,0x49022d06c03341920c305c02c0140099), (336,0x3820d10618204074018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 301 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2e196f8b745822a91544aa052b28493bc9d64cc261930896a4a3250123091647f23690707e83f11f10e506dc34d1a20cbc6523281930c7063631516f8a8854028613c09c04ac254124891c45622a113887042a1c50dc86e036c1a50c185d826e10f06a02e4152010 else 0x6adb565ab0d2c68f3475a28cff67e33d9904c71615309984abed5e22e3970ab6e5aeac015f6add569ab4556eab654eaa4937895948823d915487442020710027da3e11ee8f687ad3b39d84e8e74139c9c64dfa6f33781ba4dae6d33681b30d8a61e2fb97c8bd85c9) else (if page<3 then 0xab955aaaaf4ffa41d18e87b438a1bcfe67cb3e29914c8263330b9794ba658926191d47563831b18d4466e32318f8c1c5b62cb1528a0c4fe26f10987f434e19b0ca84c41f60f702d80a402dfecff57eabebdebaf577a9bd3de8ef4079ebc89e26ef073138fdc76e2d else (if page<4 then 0xd44e9f34d1a55d1a68bb39d99eccd660f30397ecbd65e7265930c9764b725992bc9564a7247920c8d64671b98b2c3fe1bb0a184bc1f605eff178fbaa5cb2e27711b845bcadd96eab73db7adb36d8b59da82d3f67ab3858f2c67630b17d7eabe35bead85666b03573 else 0x1dceee6f72fb91dc1edff637b11d86eb173db9b3cd2e5371ab88dc45e19f0c785dc2de1670af807bbdddc6ebb755ba6dcf6e73719b8bdc56e2370fb6dda8ed03629afbd716b6f593abc))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 28, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 284) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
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
theorem origin1Pg284 : ∀ k : Fin 3, 7234 ≤ seedRef (284+k.val) ∧ seedRef (284+k.val) < 7282 ∧ seedMask (284+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (284+k.val)-7234) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 284 ≤ i) (hi : i < 287) : 7234 ≤ seedRef (i) ∧ seedRef (i) < 7282 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-7234) := by
  have h := origin1Pg284 ⟨i-284,by omega⟩
  rw [show 284+(i-284)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 7234 ≤ i) (hi : i < 7282) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-7234) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 7234+(i-7234)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-7234) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg287 : ∀ k : Fin 1, 7327 ≤ seedRef (287+k.val) ∧ seedRef (287+k.val) < 7367 ∧ seedMask (287+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (287+k.val)-7327) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 287 ≤ i) (hi : i < 288) : 7327 ≤ seedRef (i) ∧ seedRef (i) < 7367 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-7327) := by
  have h := origin3Pg287 ⟨i-287,by omega⟩
  rw [show 287+(i-287)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7327 ≤ i) (hi : i < 7367) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-7327) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 7327+(i-7327)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-7327) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg288 : ∀ k : Fin 2, 7367 ≤ seedRef (288+k.val) ∧ seedRef (288+k.val) < 7409 ∧ seedMask (288+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (288+k.val)-7367) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 288 ≤ i) (hi : i < 290) : 7367 ≤ seedRef (i) ∧ seedRef (i) < 7409 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-7367) := by
  have h := origin4Pg288 ⟨i-288,by omega⟩
  rw [show 288+(i-288)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7367 ≤ i) (hi : i < 7409) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh4) (i-7367) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 7367+(i-7367)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt4 (i-7367) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg290 : ∀ k : Fin 1, 7409 ≤ seedRef (290+k.val) ∧ seedRef (290+k.val) < 7457 ∧ seedMask (290+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (290+k.val)-7409) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 290 ≤ i) (hi : i < 291) : 7409 ≤ seedRef (i) ∧ seedRef (i) < 7457 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-7409) := by
  have h := origin5Pg290 ⟨i-290,by omega⟩
  rw [show 290+(i-290)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 7409 ≤ i) (hi : i < 7457) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-7409) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 7409+(i-7409)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-7409) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg291 : ∀ k : Fin 1, 7498 ≤ seedRef (291+k.val) ∧ seedRef (291+k.val) < 7548 ∧ seedMask (291+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (291+k.val)-7498) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 291 ≤ i) (hi : i < 292) : 7498 ≤ seedRef (i) ∧ seedRef (i) < 7548 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-7498) := by
  have h := origin7Pg291 ⟨i-291,by omega⟩
  rw [show 291+(i-291)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7498 ≤ i) (hi : i < 7548) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-7498) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 7498+(i-7498)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-7498) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg292 : ∀ k : Fin 3, 7548 ≤ seedRef (292+k.val) ∧ seedRef (292+k.val) < 7595 ∧ seedMask (292+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (292+k.val)-7548) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 292 ≤ i) (hi : i < 295) : 7548 ≤ seedRef (i) ∧ seedRef (i) < 7595 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-7548) := by
  have h := origin8Pg292 ⟨i-292,by omega⟩
  rw [show 292+(i-292)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7548 ≤ i) (hi : i < 7595) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (i-7548) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 7548+(i-7548)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt8 (i-7548) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg295 : ∀ k : Fin 6, 7595 ≤ seedRef (295+k.val) ∧ seedRef (295+k.val) < 7631 ∧ seedMask (295+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (295+k.val)-7595) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 295 ≤ i) (hi : i < 301) : 7595 ≤ seedRef (i) ∧ seedRef (i) < 7631 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-7595) := by
  have h := origin9Pg295 ⟨i-295,by omega⟩
  rw [show 295+(i-295)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7595 ≤ i) (hi : i < 7631) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) (i-7595) := by
  simpa only [show 7595+(i-7595)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt9 (i-7595) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7631, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs290 : i < 290
  · by_cases hs287 : i < 287
    · by_cases hs284 : i < 284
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
    · by_cases hs288 : i < 288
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
  · by_cases hs292 : i < 292
    · by_cases hs291 : i < 291
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs295 : i < 295
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 36 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 36, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<36) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<36) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State10]
  by_cases h : i<7631
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7631 < 36 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7631) hj
    change Sat f (wantedMask (i-7631))
    rw [q]
    exact outGood f good _ hj
