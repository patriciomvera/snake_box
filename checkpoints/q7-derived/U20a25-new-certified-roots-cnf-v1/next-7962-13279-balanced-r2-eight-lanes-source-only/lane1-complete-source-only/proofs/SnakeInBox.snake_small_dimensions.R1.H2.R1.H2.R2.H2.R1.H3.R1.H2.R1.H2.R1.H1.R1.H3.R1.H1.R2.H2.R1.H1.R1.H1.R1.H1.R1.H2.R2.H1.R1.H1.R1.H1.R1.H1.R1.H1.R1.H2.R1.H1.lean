import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0xcd1046013005801c0080010005, 0xc8044012005, 0x148044012005, 0x37af9a204c01540700240100044018005, 0xe804401a005, 0x16804401a005, 0x26804401a005, 0x19a208c0260070037010007c022005, 0x19a208c027412a03801b807c022005, 0xdeb81c40d803c0168090022005, 0x4a00700300148098022005, 0x4a00ce03701800a4022005, 0x6402a005, 0x7402a005, 0x25006701800a4032005, 0xa404a005, 0x6f5c0e806c0340194088005, 0x32813408a005, 0x10e831814c096047022010e006, 0x4400a00200088038018008, 0x4400a00300088038018008, 0xcbb04401200500180080018008, 0x8c00e003e01b00c805001e008, 0x46007002000c8058028008, 0x4600b002000c8058028008, 0x12584600b0038010007c032008, 0x4a00d003801800a4048008, 0x4700b803c010007402800c, 0xdd5e6881820bd030808002800c, 0x6f5c0d803c01800b404800c, 0x4780bc03e010007c02c00e, 0xa703380dc05e028013c08c00e, 0x10807c02200f, 0x17807c02200f, 0x27807c02200f, 0x19a20608284038010, 0x19d0060828403c010, 0x65d8120010, 0x10807c032011, 0x208084032011, 0x19d01258084032011, 0xce80184042011, 0xd1f00c4052011, 0x3880c405a011, 0x3880c405e011, 0x30814409e011, 0x4cc24b07d01c40a2011, 0x122011, 0x7803901800b405902b0150090012, 0x32ec013, 0x7a015, 0x1b807c032017, 0x1640ae017, 0x12e017, 0x19d0125825c03c018, 0x19d012586601b00c105c0258110018, 0x6688130018, 0xce80184042019, 0xd360300042019, 0xe4052019, 0xe406e019, 0x104072019, 0x3a81c00d80438180082019, 0x3081640aa019, 0x1af407981840b2019, 0x132019, 0x49601a, 0xce8092c03c01c, 0x668813801c, 0x92c03e01d, 0xf405a01d, 0x674013c01e, 0x3f817c09e01f, 0x3f817c0ae01f, 0x3f81840be01f, 0x13e01f, 0xa001f40c204101f00e0060020, 0x142021, 0x72025, 0x14a025, 0x1b80bc052027, 0xcfe03d01780b805b82c81600ad04a022010e028, 0x69b0150028, 0xe406e029, 0x3881a40ca029, 0x152029, 0xd3600e805c02c, 0x67f015802c, 0x3881b40ca02d, 0x3e81c40da02d, 0x68f815c02e, 0x3f81c40de02f, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00d0030, 0x4001ec0c105f02f016e0b2050021c080036, 0xdb03d817c0b805b82c810e036, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b82c814c036, 0x4ce036, 0xbf02000fe071033817807c037, 0x99816e037, 0x7a039, 0xea039, 0x1a6c06002e808003a, 0xd3668fc17403a, 0x674049603b, 0x5f010007d03a01b00b803c, 0x17a03d, 0x17e03f, 0x68f83220c105c02dc1600a90530280110040, 0xd360284132040, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0xe003841820be05e02e0160040, 0xe004001820be05e02e0160040, 0x494040, 0x6082fc17a041, 0x92c182041, 0x66817409a045, 0x6681b409a045, 0x1640aa045, 0x1a40ca045, 0x18e047, 0x3c01c80e006a03481980c8048, 0x6a68190048, 0xd646a6c19804c, 0x6b1819804c, 0x27e133092c1f404c, 0x38814409e04d, 0x6b1819c04e, 0x4fe04e, 0x3f81c40de04f, 0x77834419e04f, 0x5c010007103701b00d0050, 0x1a2051, 0x35edac706b03500ac054, 0xd7a03cc0ac054, 0x1740b2055, 0x3649af507003680c005a, 0xd916bd41b405a, 0xd926bdc1b405a, 0x674049605b, 0x1e00cd04001c20da06c033c19a0ba050026c114060, 0xf003841bc0dc06c0340140060, 0x1b24d6383cc1c0060, 0xd9103cc1c0060, 0x998494060, 0x92c1c2061, 0x6d4b6460ea03901a80cc064, 0x1b52d9183a81d20a903c01a80cc064, 0x36a1b2107303900cc064, 0x40a07f03901c40de064, 0x1b40d2065, 0x3e81c40da065, 0x1f40ea065, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36460f807501e00e406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x34d806b, 0x1da06d, 0x1de06f, 0x1e6073, 0x36fe10007983841700a004c8258110078, 0x6dfc1f0078, 0xdd587f02000f307082f013a07c, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0x347c23106d03401600a004d8244110087, 0x10e86403180ea06082f41600a004e0244110087, 0xe106803341780b805802a414c0a004e8244110087, 0x3d81cc0e106b03041700b705902c014c0a004f8244110087, 0x1a6c06082f416e0a90500244110087, 0x548244112087, 0x25c112087, 0x548264112087, 0x648264112087, 0x6482a4112087, 0x6401a00b00500244118087, 0x4f824411e087, 0x57824411e087, 0x25c11e087, 0x6601b00b80500264128087, 0x26610e83a81cc0e405b82a412c087, 0x5b826412e087, 0x5b827c12e087, 0x6601b00c905b8280132087, 0x67832418e087, 0x6401600a00488238118088, 0xe082c01580a004e024411c088, 0x10e02c01580a004e024411c088, 0x64019a0b0050024411c088, 0x6401a00b0050024411c088, 0x3300d8050026412c088, 0x6a01700b00548298148088, 0x3500e805802a414c088, 0x7201b00d00648318188088, 0x7482a414a089, 0xe083601700a004c825012408a, 0x43a0ea05d02b815808a, 0x4420ea05d02b815808a, 0x34d808b, 0x8a41d80bc05802b414808c, 0x4e826c12a08d, 0x6e827413608d, 0x8741dc0be05802bc14c08e, 0x50827c13608f, 0x2fc15e08f, 0x68833c192091, 0x708344192091, 0x2210ff07782000ff07d03801b40d606a02f813c092, 0x1e6093, 0x6601b00b8050026412c094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x22106a0270130095, 0x274132095, 0x508274136095, 0x17a095, 0x32c0d605b0278130097, 0x60828413a099, 0x49609a, 0x3340da05d027813809b, 0x6681c20da06082e814209b, 0x92c13e09d, 0x30417a09d, 0x70837419a09d, 0x37c0fe05f82d815a09e, 0x6f81fc0bf05d02d815c09e, 0x7781fc0df06d035819c09e, 0x1a6c06082fc15809f, 0x6082fc16e09f, 0x2b41520a5, 0x17a0a5, 0x6a01d00b805802b41520a6, 0x21c07c83d81d00d805c02c01520a6, 0x7a01e00e907303901900a8, 0x69b01720a9, 0x7883a41920a9, 0x68f815c0ac, 0x3d80f307803b41980ac, 0x30417a0ad, 0x6082fc16e0af, 0x7f830417e0af, 0x8083c41820b1, 0x1e60b3, 0x4ce0b6, 0x3041720b7, 0x7e01fa0f907b03601820b8, 0x7e01f20f607a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x3e41820b9, 0x67404960bb, 0x7f01fa0fa07a03b01b80bc, 0x8083fc1820bf, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083e41e20c1, 0x1c407203501980c5, 0x7483441920c7, 0x7a01f00f007483981c80c8, 0x4cc24b07d03841a20c9, 0x27e133092c1f40cc, 0x3dc0fe07803bc1cc0ce, 0x4fe0ce, 0x7883bc1d20d1, 0x1e60d5, 0x1e60d7, 0x1e60db, 0x8002020fe07e03e01e00e0, 0x9984940e0, 0x1e60e5, 0x1e60e7, 0x34d80eb, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6bd358e0f3, 0x6c8b58e0f3, 0x6c935920f3, 0x408111, 0x42a111, 0x37ae111, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x37ae129, 0x37ae141, 0x37ae14f, 0x428171, 0x37ae171, 0x37ae17d, 0x37ae17f, 0x44218d, 0x452191, 0x45a191, 0x43a197, 0x438199, 0x450199, 0x45a199, 0x44219b, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x43a1b7, 0x4401b7, 0x4501b7, 0x4581b7, 0x43a1bf, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4601c5, 0x4601c9, 0x43a1df, 0x45a1e1, 0x4381e9, 0x44a1e9, 0x4421ed, 0x4601ed, 0x43a1ef, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4601f9, 0x4421fd, 0x4601fd, 0x43a1ff, 0x460201, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x358da9b, 0x364bb23, 0x37adbab, 0x3757a6c079830417007803081740b4059010007403200c, 0x7c83cc1b00c905802a414c088, 0x1a6c08c03cc1600a905301e00c205a01c0080032016, 0x33a026612586401f40e1058022010e010, 0x4620da06c02e81700a004d8264110087, 0x1b607b03041700b7059029813e087, 0x36400f3, 0xdd569b01e60d805482980f0048, 0xd3603cc1b00b105482980f0048, 0x69b01b00c105f82e816e0b00548280132087, 0xd3602e816c036, 0x34d80f306c02f816e0b00548298140099, 0xd3603cc1b00ba05802a4132036, 0x1a6c07983601520a603c012008201f, 0x6eaf4d80f306c02c01520a604c81e008201e, 0x8a419e0be05802bc14c096047022010e04f, 0x34d80f306c03001520a603c0120082020, 0x34d80f306c02a414c08803c0120082020, 0x6c8f4d811807c83cc1b00c105802a414c09f02080e0062011, 0x34d824a08c03e41e60f106c03041600a9053027c070011, 0x6eaf4d810007c83cc1b00c105f02c01520a604f8104040014, 0x1bab08083e41820710208064022005]
def ts : List Step := [⟨0x1a6c07983601520a603c0120082020,56,0x156038002780df0230025807880ff02a803bc078007800e005400a98173020605d0050817202e20288090015c010000a005c80b502e001e40b7811b014a056008a00a80238047407f00f6024a04a40af004a001e000005780db008000ec0b6816c02ce05980ac815a⟩, ⟨0xd3603cc1b00a905301e0090041,29,0xb3016a03fc0140041012c01e4015003c007a01400ba803b02da01280b6011b02b005640ad01150234047407f00af01b603d80b30167⟩, ⟨0xd3607003500f306c02f816e0b00548298080021,19,0x2d401400ca005603c801d807302d401400ac0159015e036c07b006b00da041403b815a⟩, ⟨0x34d81c005f02dc1600a9043810003c010,13,0xb400e602d4013802802b0056407b006b00da041403b815a⟩, ⟨0x6eaf4d99fc07983041520a503c01680900380100074032011,27,0x780af80490066016800300f100a400d00ac00a801ec04980038037000601100ac815a00340010092815e0020000005780db⟩, ⟨0xdd5e9b33f8221079830415209c03c01680900370100074032011,31,0x234019801e003e01bc06f0179006e0068001800401c000fc022003402b005640ad01140150047007f00f6024a04980af0010000e000005780db⟩, ⟨0x1a6c13383cc1b00a9053027c0f0048,38,0x5b803a007605e80bc0177028204d409d013c027e04f809e80f00182059007f806602b2047407f00af01b603d80b30167012201ac0ad806c00da04140748046009c01dc0bb015a⟩, ⟨0x34d822110e03cc1b00a90530250112078024008002800c,35,0x7c04700de0212033408180f40144057408f812002b8020005c811b014a056405401160238047407f00af01b603d80b30167012201ac036810500ee05680bb014f⟩, ⟨0x4fe22905f02c015e0a604b0238110087,3,0x5b80890086⟩, ⟨0x34d80f306c02dc1520a604f81e0090011,61,0x7a010604400be801e01ac01a4068000200e605e4078805201e403280be000402ee038001d8141027405ac09e013e027a03c0060806802c8046c06881590228047408f00fe01ec04980af016602ce0398048806b02b601b0036810501d200400bd8007008c013803b817602b4000005780db⟩, ⟨0x34d80d805f02c01520a6043810003c018,19,0x3c803980ca028a04e809a8134019202dc03900390076056407b006b00da041403b815a⟩, ⟨0x69b01e60d8054829813e0780240080032011,55,0x10804a008b0212040c04800a202ba04800ae00800172032801b815002700068001817902f4046c0528159022802a008b01150238047407b012502bc05980b3809100d6056c036006d01d20040023004e008800fc0b4817e020a01dc0bb015a0008000005780db⟩, ⟨0x34d80f306c02a414c09f03c0120032011,5,0x2b0300056803b8176⟩, ⟨0x1a6c06c02c01520a604f821c080018,19,0x4e8065013401e2032407780b700e405fc01c803b02b203d8035806d020a01dc0ad004e⟩, ⟨0x1e60c105c02c015a0a90530270130088,9,0xde01c004e006500fa01e2045008e00fe⟩, ⟨0xd3603cc1b00a9053027c0f0048,34,0x588131025e04ec09c00ca01e401cc06300c501de060c05d80b5004e00a00c08044030403a4027011b02b0056405780db01ec059c035806d020a01dc0ad0176⟩, ⟨0xcd1046006e02000f8064022005,3,0xfc0050044⟩, ⟨0x34d81a908c03cc17c0b8058010003e019,24,0xc605a40c2802600a001cc0a2013c027404dc08e80fe000002bc06d80ea008e01200ac806b00da041403b815a⟩, ⟨0x3757a6c13f09984961f807983c01b00c105c02000f004501c80b4048011,22,0x8080ac014001b8006007a00f6020c088011b014a02a008e811e000002bc06d8165025a0578034806a⟩, ⟨0x1babd3609984961f807983c01c00d806082e010007802280e405a024010007c022008,18,0x4a80a1006000c400b0025010c061c08d80a501500478092015e0010000005780db⟩, ⟨0x1a6c08083cc1e20e906082a40f0048,9,0x15c0240020005100f70216046c05280a8⟩, ⟨0x69b01e60d805f02a414c08803c0120032011,66,0x4780a1011800c401b80160034007000c800603100624057007500ec053c0a0813c00ca00080b48066001006140020029023602940540116023a047807f0124008a02440750047009005640358044001e000005780db0196014802d00f1019406180250184024a05780b3016701ec056c036006d020a01dc0bb015a⟩, ⟨0x9fc1de0d1,3,0x2200890086⟩, ⟨0x11087f83f01ee0f407782000f307783a41b00d105f02e013c091,16,0x222036806c00d9021c040c08a0116022a046406d811a0238047408f0113⟩, ⟨0xb802000fa07103701a00a002d,2,0x44805c⟩, ⟨0x34d80f306c02f81520a604401e0090019,74,0xae00800240058005080a0031a02b80c600ac020c035007c81130114031006380c8014e04c40aa014c02a2052c06a8156029c05200a281420286050403980bc004c00a00c5005a01f0027c07880cb0194046c05281580150047008f00af01b6059409600e602b601b0075004700900564035806d020a01dc0c3004a030805680bb0167024a05780b300f6⟩, ⟨0x1a6c079836017c0a905301e0090019,52,0x1bc0388066807301e8050409e80a2017e0194090016900cc05700c28029010000a005b00b9016a063808d80a502b002a008c811a0238047407f0000015e036c07b012502bc05980b380e601d4011c024004a03080564035806d020a01dc0ad0176⟩, ⟨0xd3603cc1b00be05482980f0048,22,0x67007301c201c801d818f01a2036c07b016701d4011c024004a03080564035806d020a01dc0ad0176⟩, ⟨0xe083601700a004e826412408a,2,0x6700e1⟩, ⟨0xd3604601e60b005482980f006102d00e0032016,3,0x58401e015a⟩, ⟨0x1ac7d3607e01e60d806082e00f0060,11,0x424081809401440574090011b014a02a008e011d⟩, ⟨0x34d81c1079836015e0a905302800f0048,64,0x1d6024c088009501dc0448051010d018605800658015017202000ae0193032400fc01b00e402d203fc06b80fc01f6046c05280a8022c045408f0001000002bc092815e02cc059c048806b00da04140c801320290050409c8151028605240a2803b0322011c024004a030801dc0bb00f601b603440ac815a⟩, ⟨0x1a6c0e083cc1b00a905302800f0048,39,0x1900b48185005200a005b00b5019403c406781940076064409c813c0286050408d80d102b0047407f0000015e036c07b012502bc05980b38105008e0120025018400ee05d80ac815a⟩, ⟨0x34d817008083cc1820b705802b41520a604e826c11207f03c012006c02f,40,0xc200bc02f00a6014203480c4809f01a603cc09000dd026e04f80ae00bf00c8020001400b6017202d408d80a502b005640ad00a80232046808e011d01fc02bc06d80f601d402b803300f1⟩, ⟨0xdebe9b02020f305f82c01520a605001fc0f004802000d803e019,65,0x2001201f00418033010c0130025804d00a2008400d801a004800100148028018802f401c00bf01a604dc02a007101940658078805d01f003ec0b48066023600d00ac00a80232046808e011e01fc016007b0125024e04b0073009102b601b0075004700900564035806d020a01dc0ad0070001e000005780db⟩, ⟨0x69b01e60d805b82a414c0a004401e0090019,59,0x25405100d902c002000ae019301740548014013a0016034c065005401e203e003880fb023602940ac00a8023803f800000af01b60160073015b00d8064801f8036032e02b40838074032a03d8075004700900564035806d020a06400250184012201dc0bb015a02ce04940af0166⟩, ⟨0x6b1f4d810107983040f0060,8,0x2120250051015d0240046c05280a8⟩, ⟨0x1ac6cbb099849614e07d03841920c705e02e01600a9053028013a08804381fc0e201f,14,0x1280280044021005900870096020c08800850224030c03f010f⟩, ⟨0x668823003700f8064022005,2,0xc28029⟩, ⟨0x34d80f306c02a414c0a004401e0090019,62,0x66010c028e051805800b203340280084010f012a02880b000ff0330046c05281140150045808c811e02ca04a8073006c010005700cc8192007e00d804880280336065c056810700e8065407b00ea008e0120035806d020a01dc0c8017602ce01280c2012502bc059800000af01b605600ac815a⟩, ⟨0x1a6c07983601520a605001e0090019,34,0x5c819c010005700cc8192007e00d80cb80af01b604940af0091015a041c03a019501ec03a80238048009406100ac8167032001ac036810500ee05680bb0166⟩, ⟨0x1a6c07983601520a605001e00c0048,62,0x2f805c005c00c405601620214025405000a202c002000ae019902360294054011e02ca04b00af0166015c03fc098005a01d80500099810702d006400ad806c013e0624065813a026802f807080b70076067405780db00e8065407b00ea008e0120025018402b2059c035806d020a01dc0ad0176⟩, ⟨0x4cc24b0b803e810007103601a005a011,3,0x17c0170031⟩, ⟨0xd3609984962000fe07b032017e0b804041fc0f807983c01c00bc05802b014009d04702200fe078034017807c037,32,0x20c03e406a00c7018800a00cf805b0134019c0518117014002a808d80a502b0056405401190234047008f016501cc02b802d015b00d801b4082815a⟩, ⟨0xd3603cc1b00a905302800f0048,87,0x20400a00c7002600a004f019f01320170033812101420574090015c010002b00b001010340013404b819e0312027c02d00d7019603b0076813a0260050009a013302ae05540a9814d01fe02f80b1816801c205ac05b803b033a02b408380ae00e8065405200a5023605600540116023a047800000af01b603d8096012e02bc05980b380e602b601b00750047009001280c2015900d601b4082807702b405d80380190⟩, ⟨0x69b01e60d805482980f0048,46,0x5f80b601ba015007880f801f605a4033018500760388072802600a006840c800ea008e0120025018402b601ac036010500da039803b817602ce04940af016601ec016008d815902b4046408d011c01fc000005780db⟩, ⟨0x34d821c07983c01b00c805c02a00f0048,15,0x288090010202b803d4040011b014a02a008c811a023804740a5014f⟩, ⟨0xce8092c2300b704b821c052011,10,0xd002b007c003c01d80c0007005640028000⟩, ⟨0x6f5f4d826612587e03c019a07983601820b804c01e0052011,56,0x124044804100830210002407400a0000c025402b808c008602680478120014602880550102013e00dc00d001d00060044015803e001e00ec08d80d1014a056405401160232046808e011d023c059400900e60122001400000af01b600b4036006d020a05680928128⟩, ⟨0xdebe9b04cc24b079836016e0a603c0120080011,37,0xfd00e6018807800e70346038407180c201b801c80d2814f0282052409a8136027804fc09e8064034801a00800116023a03f805780db00aa0688073006b020a01b40ad0125⟩, ⟨0x1bd7034819406002d0120030010005,5,0x350040000804e007d⟩, ⟨0x6f5f4d826612583cc1b00a603c0120080011,58,0x5480b8020800ec01c802b00a0042404a8080004600b00ae00aa002e006009000a30062026004d007f034e002002c8053001a0074007005602d2069809401240148029408d815802b202a008c811a023c05940090032000a000005780db005a01540d1006c00d60414036815a⟩, ⟨0x11104001fc0fa07203881a00a0030,7,0x26c04e806000be04ac0918122⟩]
def os : List (Nat × Nat) := [(373,0x1a6c07983601520a603c0120082020), (374,0xd3603cc1b00a905301e0090041), (375,0xd3607003500f306c02f816e0b00548298080021), (376,0x34d81c005f02dc1600a9043810003c010), (377,0x6eaf4d99fc07983041520a503c01680900380100074032011), (378,0xdd5e9b33f8221079830415209c03c01680900370100074032011), (379,0x1a6c13383cc1b00a9053027c0f0048), (380,0x34d822110e03cc1b00a90530250112078024008002800c), (381,0x4fe22905f02c015e0a604b0238110087), (382,0x34d80f306c02dc1520a604f81e0090011), (383,0x34d80d805f02c01520a6043810003c018), (384,0x69b01e60d8054829813e0780240080032011), (385,0x34d80f306c02a414c09f03c0120032011), (386,0x1a6c06c02c01520a604f821c080018), (387,0x1e60c105c02c015a0a90530270130088), (388,0xd3603cc1b00a9053027c0f0048), (389,0xcd1046006e02000f8064022005), (390,0x34d81a908c03cc17c0b8058010003e019), (391,0x3757a6c13f09984961f807983c01b00c105c02000f004501c80b4048011), (392,0x1babd3609984961f807983c01c00d806082e010007802280e405a024010007c022008), (393,0x1a6c08083cc1e20e906082a40f0048), (394,0x69b01e60d805f02a414c08803c0120032011), (395,0x9fc1de0d1), (396,0x11087f83f01ee0f407782000f307783a41b00d105f02e013c091), (397,0xb802000fa07103701a00a002d), (398,0x34d80f306c02f81520a604401e0090019), (399,0x1a6c079836017c0a905301e0090019), (400,0xd3603cc1b00be05482980f0048), (401,0xe083601700a004e826412408a), (402,0xd3604601e60b005482980f006102d00e0032016), (403,0x1ac7d3607e01e60d806082e00f0060), (404,0x34d81c1079836015e0a905302800f0048), (405,0x1a6c0e083cc1b00a905302800f0048), (406,0x34d817008083cc1820b705802b41520a604e826c11207f03c012006c02f), (407,0xdebe9b02020f305f82c01520a605001fc0f004802000d803e019), (408,0x69b01e60d805b82a414c0a004401e0090019), (409,0x6b1f4d810107983040f0060), (410,0x1ac6cbb099849614e07d03841920c705e02e01600a9053028013a08804381fc0e201f), (411,0x668823003700f8064022005), (412,0x34d80f306c02a414c0a004401e0090019), (413,0x1a6c07983601520a605001e0090019), (414,0x1a6c07983601520a605001e00c0048), (415,0x4cc24b0b803e810007103601a005a011), (416,0xd3609984962000fe07b032017e0b804041fc0f807983c01c00bc05802b014009d04702200fe078034017807c037), (417,0xd3603cc1b00a905302800f0048), (418,0x69b01e60d805482980f0048), (419,0x34d821c07983c01b00c805c02a00f0048), (420,0xce8092c2300b704b821c052011), (421,0x6f5f4d826612587e03c019a07983601820b804c01e0052011), (422,0xdebe9b04cc24b079836016e0a603c0120080011), (423,0x1bd7034819406002d0120030010005), (424,0x6f5f4d826612583cc1b00a603c0120080011), (425,0x11104001fc0fa07203881a00a0030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 373 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1db8ed07603ad1ce0e4470a37e1bd0d846743021788b9c5cc2e31678b305922c11580ab85582a91490a404be25e12e8968496214105081832618a0ba85d02de16a0b085802380f6078035c18e0a9054023011608904382180cc065032017c0a004f02300b8048022 else (if page<2 then 0x3c49e04eca7623b09d80e8e74438c1c48e227093841c10dfa6f136d9b3cd966b43549a90d3668132c994cc9264632098dcbf85fa2fc17acbb25c42e016a8b2e5922c41600ad855728814049f44e0251924c92248d24591d889844922290a47de3dc1ec0f2877e3b9 else 0x54d2a514f4a7853ba9d14daa6b53529a54caa4c522a90d484a40515284941ea0b50227a53c69ca4d626a134298f4c7262130097e4bda53929294349ca4c525a926491a43120890347da3c51908b845ba2b90ce855428212106282c41120490227e33f01f7cfba78f)) else (if page<4 then 0x6efb765b90da76d23625afad7a6b1b571a84d25691b471a22cd4668332998acc365e32e1968c9f649b2498d8c4e61d30cd860c2a60eb065830c15607afb57c4be15d0ae6570cb6b5b32d49688b2c595ac85622af15762b9d5c8ad756aab4d5a4acd560aaa1542a9f else (if page<5 then 0x857c2ba1590ab851c28a1430a084fc20a0ff07e83dc1da0e9073832c15e0a103681a4001fb4fc07d6be99f32f8c7c53e19ed8f6b7b4bda1ecef667abbd05e6cf1c78dbc19de4ee57673ad5d68ea174039ddccae5271e38e5c70e37712b845c1cdfd6fd37d9be4de2 else 0x121690ac85242721290247f23f11f38f647563a31cf8e2c6823371988cbc6022ff1758b5c5a62bd1518a4451a28113e89cc4be25d12a891448223f11e88ec42e215106880c3fe1fb0f3867430a1770ba85cc2e216f0b1))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 31, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4458 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 351) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg351 : ∀ k : Fin 8, 4458 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 4515 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (351+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 359) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg359 : ∀ k : Fin 4, 4515 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 4582 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (359+k.val)-4515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 363) : 4515 ≤ seedRef (i) ∧ seedRef (i) < 4582 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4515) := by
  have h := origin2Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4515 ≤ i) (hi : i < 4582) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4515+(i-4515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg363 : ∀ k : Fin 10, 4582 ≤ seedRef (363+k.val) ∧ seedRef (363+k.val) < 4631 ∧ seedMask (363+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (363+k.val)-4582) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 363 ≤ i) (hi : i < 373) : 4582 ≤ seedRef (i) ∧ seedRef (i) < 4631 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4582) := by
  have h := origin3Pg363 ⟨i-363,by omega⟩
  rw [show 363+(i-363)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4582 ≤ i) (hi : i < 4631) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4582) := by
  simpa only [show 4582+(i-4582)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4582) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4631, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs359 : i < 359
  · by_cases hs351 : i < 351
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
  · by_cases hs363 : i < 363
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
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<53) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<53) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4]
  by_cases h : i<4631
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4631 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4631) hj
    change Sat f (wantedMask (i-4631))
    rw [q]
    exact outGood f good _ hj
