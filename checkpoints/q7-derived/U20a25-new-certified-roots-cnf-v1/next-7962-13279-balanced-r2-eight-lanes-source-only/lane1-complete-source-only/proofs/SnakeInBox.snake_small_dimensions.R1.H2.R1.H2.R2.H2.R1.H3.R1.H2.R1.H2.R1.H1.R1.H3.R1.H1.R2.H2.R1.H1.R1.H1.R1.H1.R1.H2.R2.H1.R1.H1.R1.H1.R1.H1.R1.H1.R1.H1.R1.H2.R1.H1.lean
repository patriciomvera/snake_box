import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0xd3603000e804101f00f007403801b00c004001f00a0044010005, 0x69b022004101f80e804001f00d8044010005, 0x34012005, 0xc8044012005, 0x94012005, 0xe804401a005, 0x16804401a005, 0x4400a0030010004401c005, 0x23004100c8058022005, 0x6f5c49407202080e806e01e00e8064022005, 0x6bd023811806b035008203700e8064022005, 0x2300580208064022005, 0x23805c0208074022005, 0x69b02380c002e0078022005, 0x19a208c0260070037010007c022005, 0x19a208c027412a03801b807c022005, 0x6402a005, 0x7402a005, 0xb404a005, 0x1a6c08c03001740980480160074005, 0x114831814c096047022010e006, 0x19a208c0260070037010007c028008, 0x19a2125046013006001c007c028008, 0x23802000e806802800c, 0x1bab08e030417a061010007402800c, 0x6f5c0d803c01800b404800c, 0xca404400a0030010005c02200e, 0x4780bc03e010007c03400e, 0x17807c02200f, 0x11e00f, 0xd3603cc1d00e106c02a414c0a004401e0090010, 0x65d8120010, 0x208084032011, 0x19d01258084032011, 0x20808403a011, 0x20808403e011, 0x308104042011, 0x1a6c02080e8062011, 0x388104062011, 0x3881840a2011, 0x4cc24b07d01c40a2011, 0x122011, 0x7803901800b405902b0150090012, 0x32ec013, 0x4780ba05b01f008003e016, 0x1b807c032017, 0x5b80fc06e017, 0x1640ae017, 0x12e017, 0x19d0125825c03c018, 0xce8099849419808e0360170088043816c082018, 0x668835019806c03041520a604b021c082018, 0x6688130018, 0x1a6c08c03cc1c20c105802a414c07803081680b204801c008003e019, 0x20808403e019, 0x104072019, 0x3a81c00d80438180082019, 0x1af407981840b2019, 0x132019, 0x3340da04f027013601a, 0x49601a, 0x1d807c03a01b, 0x92813601b, 0xce8092c03c01c, 0x37579a212504001e60e105e02e814009e04c82280f801c, 0xcd106701780a004d025011801c, 0x668813801c, 0x20808403e01d, 0x3340da04d821c03e01d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3081740b601d, 0x3e81840ba01d, 0xdd587f02000f305e01840ba01d, 0x674013c01e, 0x2080fc06e01f, 0xbf02000fe07d03b016c07c01f, 0x3f810407e01f, 0x30817c0b601f, 0xdd587f82000f305f017c0b601f, 0x3f81840be01f, 0x13e01f, 0x14003f81c408203c01c00dc060020, 0xa0020008203e01e00e0060020, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0xa001f40c204101f00e0060020, 0x50018008002080f8060020, 0x3647a6cd1f03e41e60ea06c03001700a904e826c10e04101f00e8070020, 0x142021, 0x34800c105880b8058028, 0x34d80c105d02c4074028, 0x69b01b00b805b82c01480a004c822010e028, 0x1a6c10e036016e0b004c822010e028, 0x1a6c0d402e016e0b0052022010e028, 0xd3602c4122028, 0x152029, 0xd3600e805c02c, 0x67f015802c, 0x7602d, 0x10407a02d, 0x3e81c40da02d, 0x1a4005b02b806c02e, 0xd36010407a02e, 0x68f815c02e, 0x2080fc06e02f, 0x7602f, 0x5c010007103601a00a0030, 0x1a6c0388104074031, 0x162031, 0xdb03d817c0b805b82c810e036, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b82c814c036, 0x1a4005b02b8158036, 0xd2067f416c036, 0x68f816c036, 0x4ce036, 0x104072037, 0xea039, 0x1a6c06002e808003a, 0xd3668fc17403a, 0x1a4006082c415203b, 0xd2002b815803b, 0x17603b, 0x674049603b, 0x5f010007d03d01d00b803c, 0x1f408203d, 0x17a03d, 0x5f810007f03d01b80bc03e, 0x4081fc08203f, 0x17e03f, 0x494040, 0x4081c40c2041, 0x4081fc0c2041, 0x4081f40e2041, 0x6082c4142041, 0x6082f4142041, 0x6082fc142041, 0x6082f4162041, 0x6082fc162041, 0x808304162041, 0x6082fc17a041, 0x80830417e041, 0x92c182041, 0x6a68190048, 0x1ac606702400c2051, 0x1740b2055, 0x1d40b2055, 0x7081840ba059, 0x3649af507003680c005a, 0xd916bd41b405a, 0x3e81840ba05b, 0x3f81f40f605b, 0x674049605b, 0x7082040c205d, 0x4081f40da05d, 0x1ba05d, 0xd9103cc1c0060, 0x998494060, 0x8083841a2061, 0x8083841ba061, 0x92c1c2061, 0x36a1b2107303900cc064, 0x1f40ea065, 0x1dc0de067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36460f807501e00e406a, 0xdbf6d441d406a, 0x34d806b, 0x1da06d, 0x1e6073, 0x6dfc1f0078, 0xdd587f02000f307082f013a07c, 0x6eac3f8100079837017807c, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0x10e86403180ea06082f41600a004e0244110087, 0x22505c02dc1600a90500264110087, 0x548244112087, 0x548264112087, 0x57824411e087, 0x25c11e087, 0x67827c11e087, 0x6601b00b80500264128087, 0x26610e83a81cc0e405b82a412c087, 0x4f826412e087, 0x5b826412e087, 0x3701b00c104e8268132087, 0x6601b00c905b8280132087, 0x67832418e087, 0x6401600a00488238118088, 0x10e02c01580a004e024411c088, 0x6401a00b0050024411c088, 0x6601b00b804c8258128088, 0x10007c83cc1b00b8050026412c088, 0x3300d8050026412c088, 0x6a01700b00548298148088, 0x6a01d00b80548298148088, 0x3500e805802a414c088, 0x43a0ea05d02b815808a, 0x4420ea05d02b815808a, 0x8901d40c105f82dc15808a, 0x34d808b, 0x18c06602b012008d, 0x56827412208d, 0x67817c0a004f826812c08e, 0x6781bc0be050027c13408e, 0x50827c13608f, 0x3601780bb05c02c414009f04e826412c090, 0x6801c00c00508278138090, 0x708344192091, 0x65db292092, 0x1e6093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x22106a0270130095, 0x274132095, 0x508274136095, 0x14a095, 0x17a095, 0x7d036017c0bc05d82e01640a004f8274132096, 0x43a0ea07302f81700b7054829814a096, 0xdb03d817c0b805b82c814c096, 0x1a6c07983841b00bc054829013a099, 0x708304142099, 0xce80384142099, 0x8741f40be05e02ec16409a, 0x8841f40be05e02ec16409a, 0x8901f40be05e02ec16409a, 0x8c41f40be05e02ec16409a, 0x49609a, 0x3340da05d027813809b, 0x5d827c13a09b, 0x5e828413a09b, 0x5f828413e09b, 0x6f828413e09b, 0x2fc17609b, 0x70830414209d, 0x30417a09d, 0x7e83841ba09d, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x2b41520a5, 0x17a0a5, 0x6082c415a0a9, 0x6082c415e0a9, 0x7883041620a9, 0x7883a41620a9, 0x69b01720a9, 0x7c83a41920a9, 0x15e0ad, 0x3b41620ad, 0x1760ad, 0x3dc0f0077839819c0ae, 0x3bc1620af, 0x6082fc16e0af, 0x1760af, 0x1e60b3, 0x4ce0b6, 0x6082fc1760b7, 0x7f830417e0b7, 0x7e02000f907b03d01b00b8, 0x7f830417e0bb, 0x67404960bb, 0x7f01fa0fa07a03b01b80bc, 0x7f02000fd07d03d01d80bc, 0x7f81fe0fa07b03b81bc0be, 0x3fc10007f83cc1bc0be, 0x7f82000ff07d03d81dc0be, 0x8002020fe07c03c01c00c0, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x7a01f00f007483981c80c8, 0x1e60d5, 0x1e60d7, 0x1e60db, 0x9984940e0, 0x1e60e5, 0x1e60e7, 0x34d80eb, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6bd358e0f3, 0x6c8b58e0f3, 0x37ae111, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x37ae141, 0x37ae171, 0x37ae17d, 0x37ae17f, 0x44218d, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43a19b, 0x44219b, 0x46219b, 0x44219d, 0x44019f, 0x4381a1, 0x4621a1, 0x4381a9, 0x4401a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4581b7, 0x4621b7, 0x4381c1, 0x4481c1, 0x4601e9, 0x4601ef, 0x4381f9, 0x4501f9, 0x4601f9, 0x4381fd, 0x4421fd, 0x4601fd, 0x43a1ff, 0x4401ff, 0x4601ff, 0x460201, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x34d9a41, 0x358da9b, 0x364bb23, 0x37adbab, 0x69b01e60f107083601520a604401e0090010, 0x7c83cc1b00c905802a414c088, 0x1a6c08c03cc15204101c0080032016, 0x3757a6c11803cc1e00e907083601900b80240104070020, 0x1a6c12503cc1b00a90530264122060, 0x4620da06c02e81700a004d8264110087, 0x1b607b03041700b7059029813e087, 0x49419a06d02e813c09b, 0x1a6c06082e81620a9, 0x36400f3, 0xdd569b01e60d805482980f0048, 0xd36092c36c14008e04601e60c005c029813009003c012006e030, 0x34d8266125850023811007983801620a901c008003c008]
def ts : List Step := [⟨0x34d826612588c428011c08803cc1c00b10548284070008,35,0x3e803200de00cc03c4070805601de000c029816d023c048c0848000016a0368080006f004201840ac815a007c03b80ae007a00f20174031010f00fc056c09d805b⟩, ⟨0x33f82310a003cc1800ba05c02a414209b02080dc06001f,16,0x1f4019006f006601e2038402b00ef009a014c08f0123021204ec03b805b⟩, ⟨0x69b0496231079836016c0b105482980f0048,63,0x54c0ab00b1022603c804e801b00c602cc03580830168038c02b0057013c031c02400f3001e00cc020804c02de0018002016e01d2016c0b300b9007805b003b80750214047800000b501b404000940129025404b00b0016b00de0084030815902b403b80ae007a00f20174031010f00fc056c09c014a⟩, ⟨0xce808c41ec0da06c03001740b805b82c81520a604d8264120087,12,0x1ae03c807000e6018e03a40600166017204e00a5013f⟩, ⟨0x34d824b11883cc1b00b105482980f0048,32,0x6401c4005016c006c05c40b8014a023c04900848000016a03680800129025404b00b0016b00de0084030815902b403b803c805d00c4043c03f015b⟩, ⟨0xd36092c36c14008e04601e60c005c02dc14c09804801e0090030,17,0x7102d804900848032001400d803c810f00fc000005a80da004205640ad015b⟩, ⟨0x6eaf4d824b0fe03cc1c20c003c01680b205602400e006c0300100050022008,30,0x5800b40100020402c80440004000c007000f012a025001600a3005a05640ad00ae000002d406d0128025404b00b0003e00f2043c03f015b⟩, ⟨0x6eaf4d824b0fe06681e60d805882a40f005a02c812006c019,44,0xb402a807780980006014c01d816d007405d003b0122015802b808f0100025004a8096006f007c03b803d0012000a008c01c8031001401e402e810f00fc000005a80da00420184031015902b4056c0948160⟩, ⟨0xd36092c1e60d805b82c41520a604c01e00b4048,38,0x240056008200c000b8175027405180b98039004600280028012002a00d800000b501b40400094812a025805800b5806f004201840ac815a00f20174031010f00fc056c0aa0172⟩, ⟨0x3757a3e0ff03cc1800b102080f006e020,16,0x20c045003500b300d6020c04200b400ac015c0920125025805800378077⟩, ⟨0x6eaf4d9a3e0ff07f01e60c0058810406e020,18,0x8880b402060164059006400d602000330069010205dc091812502580580037815c⟩, ⟨0x19d01258104042011,3,0x1040128024⟩, ⟨0x1babd3607f03f00f307803701b00bc05c02040f0041,11,0x22005400b1021a02d009100ac015c048c092016a⟩, ⟨0xdd5e9b046010007983801b00bc05c01e00ba01d,11,0x27c055004b021a048805600ae024604900a88154⟩, ⟨0x8003fc1ee0f404041f40f807b03c01d20e607203801bc0c706002f8162087,6,0x8281060186044808d8115⟩, ⟨0x69b04960f306c02dc1620a905301e00b4048,85,0x110016402b4025006d0054025c054815f024c049c0af0092020205f00bd817a002c027807900f301aa003807f80a701ae011006580e901c0038807180c9018e050009f0133029002f803880c0017205d809100ac015c047809001210246049009281090002000005a80da020004a8096816000de03b80a6814e02a2056003b017802f20084030815902b4055c0aa017200f20174031007a00fc043c0ad816b⟩, ⟨0x34d824b07983601620a905301e00b4048,19,0x1d40be817802f2055c0aa017200f2017403d010f00fc05ac010806100c405640ad015b⟩, ⟨0x6bd34d824a08c03cc1b00c905f02e015c0ac053028006c011,19,0xec0068036018404dc0a480a000e401cc03b015d02b4056c0920109000002d406d0085⟩, ⟨0xd7a674023811807d03d81ac0d405f02f01760b805b82c814c09802080dc022005,16,0x1d6051807800e6009801100190017001800880050005002400d80ad0077⟩, ⟨0x35e99d008e04601f40f606c03581a80c905f02f01760b805b82c814c0a0043810406e011,7,0x51409980e6018403000c00000⟩, ⟨0x4941b707d03681b00be05e02ec1700b20500264110087,11,0xf407000bf017a0324020013701d604e80a48146⟩, ⟨0x34d8140040010406e030010007c02200f,5,0x6900aa00780268077⟩, ⟨0x37561fc08003cc1780610208074022005,4,0x9600380950160⟩, ⟨0x34d823007983601620a905301e00b4048,72,0x1f00350059813d00a803ac04000f0016001100c2004c0306007c0048029010c009808f80a00214060403b817f0124057804c0127015002a8086815402a20488056011c015c047808e8123024804940848000016a03680b50100025004a4095012c02c005ac037802100c201880ac815a02b6022407f00fc011a023007e808e010a05a408b017e⟩, ⟨0xa001f40c204101b80c004001f,3,0x1600268077⟩, ⟨0x1a400db03cc17c0b805702b014c036,4,0xe401cc0920109⟩, ⟨0xcd1066833011806d03601700a004d821c070037010007c034011,6,0x5e80e0007a00400298000⟩, ⟨0x19d00cd066023811806d03601760b8050026c10e03801b8080034011,9,0x70032004c02200f0009806200ad0000⟩, ⟨0x1a6c07983601620a905301e00b4048,42,0x5f804c006a00d80128022031201dc0c3804001da051009d814a027006140b480fd0118023407e0089022c02140bf015d023c049408480b501b40400094812a02c005ac010806100c405640ad015b⟩, ⟨0x67401b00bc05d82e01620a0048021c082021,11,0x35805f804c008800d80128024004400840ac815a⟩, ⟨0xcd109282380fa07b03681b00be05e02ec1700b2054829814009f04c821c0b6011,13,0xe00920280022010a01c8059c05f8182017200000428116⟩, ⟨0x6f5f4d8100079836017c0bc05d82a414c0a004801e00b603a01b80c004001e,47,0x24c050001c024e042805e001f0154059c069810d028c04f40a780eb01d403c002200320016002801b018c0098048805600ae023c048c09201250212036400000b501b404000940129025400840ac815a010a045804d815b⟩, ⟨0x1babd3604001e60f006c02f81780bb05c029814009604401e00b6037018008003e011,37,0x183003a02180200051014003a80aa810a015004cc07300c80192048805600ae024805a8095812c009a0608008015a025205800000077010a026c0ad80b501b40424092811e⟩, ⟨0x6eaf4d810007983c01b00be05e02ec1520a605002400f005b01d00dc060020,35,0x54c0580134030c011001a011f01400038085002e018000c80c700b900780040026818d00ee000005a80da020004a4095012b02580580010815902b4021404d815b⟩, ⟨0xd3603cc1b00b105482980f0048,63,0x19c00d80080028017000f00090100013001480b001e002a0022010d0308053c0758153028a051808f80a0030e01d80c7818b02d201ec04700fd0118023407e00fe01120458042809b03140084030806f02ba0488056015902b4056c0570123024804940848000016a03680b50062020004a00b0016b⟩, ⟨0x375610107083040c205b02080c004001f,15,0x1e003f80580134013c04c8080016602c808d0119016804b00970160⟩, ⟨0xd36092838211c08c03cc1b00be05e02ec1700a60500104040011,19,0x62403b8040030e04d40750139028a05300a5815d02b604780928109016a03680840104⟩, ⟨0xdd5e9b02020f306082f81780bb05802a414006102d810403e011,31,0x3b002000b7017200740080183009a01dc0850076023e0644028015a02b604940848000016a03680800129025604b00b00091004a009c03e80b4⟩, ⟨0xcd1099c49411807d03d81b40d805f02f01760b805902a414c0a0043810403e011,10,0x730182018002e40080077021401d80000025⟩, ⟨0x69b01e60d806082f81780bb0548298140078024010403e011,40,0x12405fc0af01860130049c05900aa023204600c9811f0140065007c8192024402b00ad015b015c04780920125021202d406d0100025204a8096016002d60640048802502100410013807d⟩, ⟨0x34d80f306c03041780bb0548298140078024010403e011,35,0x30407b80440164011c0080087030c01dc08f80a0016601cc085010e01e8042c0420195004e0410084007d02ba05680ad8000016a0368094812c02c005ac0488025⟩, ⟨0x3757a6c12504001e60e105e02e814009e04c818408203e01c00c0040011,14,0x4e0047001c010802c00d002b4056c00000b501b404a80960160⟩, ⟨0x47007602000f8074022005,4,0x3200fc0038013⟩, ⟨0x1babd3609282000f307083601780ba05482800c204101f00dc03e011,32,0x1a2010c06d8168027804c009c8134026603e805e80e7002201100cc0027032e0478080012a00a600ac008007702b4056c0948160000002d406d0025⟩, ⟨0x69b01b00c105f82e816e0b00548280132087,10,0x7d00cd00be0178083812201a0018808000b9⟩, ⟨0x6eaf4d80f306c030417e0bc05d02c01520a002080dc03e011,18,0xcc811f014004280cd001000ee05680ad8000016a03680948160012200940420090⟩, ⟨0xd3602e816c036,9,0x10200d00190036006500f401d003a815d⟩, ⟨0x34d80f306c030417e0bc0548298140078024010403e011,59,0x29005280a6010401fc055804e0134020005780b0021a01100a9014f001c02f801b8096006400e4006800a00a4021c01b00b3033404300ce011f014001d80cd809001080488056015a02b6048009081230248000005a80da02d40400094812a025c04bc0b0016b032002440128196⟩, ⟨0x1babd3603cc1820be05e02e81600a90530280130078024010403e011,37,0xa80050046008b819101f200dc0a5811f017c067003b0032002e006001c800d001400140090036024402b00ad015b015c04800908000016a03680b50100025205800488025⟩, ⟨0x69b01e60d805f02e81700b004c822006c028,8,0x28a017c038019c0248042405a80da⟩, ⟨0x34d80f306c02f816e0b00548298140099,11,0x39402f805e018004880908062020002e405a80da⟩, ⟨0x1a6c07983601820bc0548298140078024010403e011,36,0x100015001400b3016402a008d01190230045c0cc811f014004280d0004d00ee067c05c819e033a065809100ac015c02d406d016a00c40400096016002d606400488025⟩, ⟨0x69b04940f306c030417c0b00548298142099,14,0xa280e600be0300085011f01d002e40920109016a03680310100⟩, ⟨0x1a6c08e04601e60d806082c01520a6050810403e011,22,0x70044012c03d408f8076002e006001c800d000a004801b01a2011605680ad8000016a03680488025⟩, ⟨0x69b01e60d806082a414c078024010403e011,26,0x801a000ee042803b00a00034001c0098044011e03d80d081a3004a05680ad8000016a0368094812a02c005ac0c80091⟩, ⟨0x1d40c105e82e01600a9053024410e041,11,0x2d80990130028605040a000ca011403d807d80b8⟩, ⟨0x1a6c12503cc1b00bc05482981480a004e01e0090010,40,0x236043406c00a100400584063011f01760428064805e02ca037c0a68150026e04c806e81440284050c0a080ca023804800908123024804240310100032002e0010815902b4056c05a80da⟩, ⟨0x69b036c11807982b01520a6020808003e019,12,0x21001cc0ce0071005e00c80b1803902ba04900848100⟩, ⟨0xd3602d8158036,4,0x21001cc0ce015d⟩, ⟨0x34d80f306c030416c0a9053028013809903c012008201f,48,0xdc011c03e0086017402a0063016201b0059002680770350058408f810a02ba02b0057016a025805800b58045008803e80b28138026203300a10136017a03880d301a5024402440800190017000840d2015902b4056c05a80da⟩, ⟨0x1a6c07983601820a9053028013809903c012008201f,21,0xcf034006a409a80bd01a0038807d01a6034a00840ac815a02b6064008000b501b404880d20091⟩, ⟨0xd3603cc1b00c1054829814009c03c012008201f,41,0xeb019c033c05d00460350031409d002f028e05140a30163034e00e401b01aa01f40698022804401a004780928109025205800b580910170069401081a402b205680ad8190020002d406d0122⟩, ⟨0x6eaf4d80f306082dc1600ac054829814009d048810403e019,43,0x7400f8052009e010006300b301b8028408d00a201c4047c05000f900c001d8067814b028404c409e002f028e05140a4014602c6069c01c003901a00188094812b02c0024405c01a5020002d406d0122⟩, ⟨0x6eaf4d80f306c030416e0b005602a414c0a004e824408201f,13,0xcf016e068001b01ac024403400ad015b020002e005a80da⟩, ⟨0x3757a6c07983601820b705802a414c0a004e824408201f,28,0xe200bc05d8163018800e001c8132028a00d80a1814000bc032806900fa035a05680ad812402120188080012902c002e005a80da⟩, ⟨0x1a6c08c03cc1c20d805e02d815a0a904e810404001f,10,0x178163006c01dc073819c01f404100ad015b⟩, ⟨0x1a6c08c03cc15204101b808003e019,3,0x58c0178077⟩]
def os : List (Nat × Nat) := [(366,0x34d826612588c428011c08803cc1c00b10548284070008), (367,0x33f82310a003cc1800ba05c02a414209b02080dc06001f), (368,0x69b0496231079836016c0b105482980f0048), (369,0xce808c41ec0da06c03001740b805b82c81520a604d8264120087), (370,0x34d824b11883cc1b00b105482980f0048), (371,0xd36092c36c14008e04601e60c005c02dc14c09804801e0090030), (372,0x6eaf4d824b0fe03cc1c20c003c01680b205602400e006c0300100050022008), (373,0x6eaf4d824b0fe06681e60d805882a40f005a02c812006c019), (374,0xd36092c1e60d805b82c41520a604c01e00b4048), (375,0x3757a3e0ff03cc1800b102080f006e020), (376,0x6eaf4d9a3e0ff07f01e60c0058810406e020), (377,0x19d01258104042011), (378,0x1babd3607f03f00f307803701b00bc05c02040f0041), (379,0xdd5e9b046010007983801b00bc05c01e00ba01d), (380,0x8003fc1ee0f404041f40f807b03c01d20e607203801bc0c706002f8162087), (381,0x69b04960f306c02dc1620a905301e00b4048), (382,0x34d824b07983601620a905301e00b4048), (383,0x6bd34d824a08c03cc1b00c905f02e015c0ac053028006c011), (384,0xd7a674023811807d03d81ac0d405f02f01760b805b82c814c09802080dc022005), (385,0x35e99d008e04601f40f606c03581a80c905f02f01760b805b82c814c0a0043810406e011), (386,0x4941b707d03681b00be05e02ec1700b20500264110087), (387,0x34d8140040010406e030010007c02200f), (388,0x37561fc08003cc1780610208074022005), (389,0x34d823007983601620a905301e00b4048), (390,0xa001f40c204101b80c004001f), (391,0x1a400db03cc17c0b805702b014c036), (392,0xcd1066833011806d03601700a004d821c070037010007c034011), (393,0x19d00cd066023811806d03601760b8050026c10e03801b8080034011), (394,0x1a6c07983601620a905301e00b4048), (395,0x67401b00bc05d82e01620a0048021c082021), (396,0xcd109282380fa07b03681b00be05e02ec1700b2054829814009f04c821c0b6011), (397,0x6f5f4d8100079836017c0bc05d82a414c0a004801e00b603a01b80c004001e), (398,0x1babd3604001e60f006c02f81780bb05c029814009604401e00b6037018008003e011), (399,0x6eaf4d810007983c01b00be05e02ec1520a605002400f005b01d00dc060020), (400,0xd3603cc1b00b105482980f0048), (401,0x375610107083040c205b02080c004001f), (402,0xd36092838211c08c03cc1b00be05e02ec1700a60500104040011), (403,0xdd5e9b02020f306082f81780bb05802a414006102d810403e011), (404,0xcd1099c49411807d03d81b40d805f02f01760b805902a414c0a0043810403e011), (405,0x69b01e60d806082f81780bb0548298140078024010403e011), (406,0x34d80f306c03041780bb0548298140078024010403e011), (407,0x3757a6c12504001e60e105e02e814009e04c818408203e01c00c0040011), (408,0x47007602000f8074022005), (409,0x1babd3609282000f307083601780ba05482800c204101f00dc03e011), (410,0x69b01b00c105f82e816e0b00548280132087), (411,0x6eaf4d80f306c030417e0bc05d02c01520a002080dc03e011), (412,0xd3602e816c036), (413,0x34d80f306c030417e0bc0548298140078024010403e011), (414,0x1babd3603cc1820be05e02e81600a90530280130078024010403e011), (415,0x69b01e60d805f02e81700b004c822006c028), (416,0x34d80f306c02f816e0b00548298140099), (417,0x1a6c07983601820bc0548298140078024010403e011), (418,0x69b04940f306c030417c0b00548298142099), (419,0x1a6c08e04601e60d806082c01520a6050810403e011), (420,0x69b01e60d806082a414c078024010403e011), (421,0x1d40c105e82e01600a9053024410e041), (422,0x1a6c12503cc1b00bc05482981480a004e01e0090010), (423,0x69b036c11807982b01520a6020808003e019), (424,0xd3602d8158036), (425,0x34d80f306c030416c0a9053028013809903c012008201f), (426,0x1a6c07983601820a9053028013809903c012008201f), (427,0xd3603cc1b00c1054829814009c03c012008201f), (428,0x6eaf4d80f306082dc1600ac054829814009d048810403e019), (429,0x6eaf4d80f306c030416e0b005602a414c0a004e824408201f), (430,0x3757a6c07983601820b705802a414c0a004e824408201f), (431,0x1a6c08c03cc1c20d805e02d815a0a904e810404001f), (432,0x1a6c08c03cc15204101b808003e019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 366 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1fd0fbc7d83dc1ec0efc7723a51d20e707123881c28df86f43751b08d206042f11738b985ca2d51698af856e2b21580ab855229f141097849a24610a08204041850c2047c1d60d805482a010e086042020c10007803b81d40e6065032015409e04e01b00d0048022 else (if page<2 then 0x3681b2cd926c73631ad0d526a432b194cca464f3261924c8c64130c9808bf05df2ee9764b9e5cd2e216dcb6c5aa2cb9648ac655a2ac9560a9053527012b094c4a3250928093e49b249924492048e243120c8fe47622e916c8b2450226912088c44521f90f0852420 else 0x54f2a69528a7c53d29e14d4a6552a2909454a12507a82d410a044f4a7293509a14c7262130097e4bda59929c931491a48523890c48223651aa8d246423011768b745722790d286741f9e3ce8e7463a21d04e8073f39e1cece727313959ca0e306f13739b84db66d4)) else (if page<4 then 0x6ab354da98d4768e34459d0ce366132e196aca264e326d92ec95649b249914c8764332158eac736373115886c3f61d30dd866c306153075832c1760b303d7ecbe25d7aead732b845bfad816bab44598acb1656aec5742b9d5c8ae35702b5d5a6acd560aaa154ca9f else (if page<5 then 0x84c424e11d088843420a10308083fc1fa0fb07c83dc1d20e706582bc14206cfda7d6be99f32f8c7b5bda5ed0f677b33d5de82f3678e3c19de4ee573bb8e9c72e3871bb8d5c62e24711387dc2ae117073819bf4de96f2377dbb2da66d2368db3ad886c3b609ac8d5c else 0x23451a18d0466e3351998cc465e32518c8c545d62dd1698af45462971488a3450227d13989a44c225f12e89544a624512088ec4422090b985bc2c215f0ae856c2b21570a4851c28a14109f))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 33, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4458 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 353) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg353 : ∀ k : Fin 13, 4458 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 4515 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (353+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 366) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4515, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs353 : i < 353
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
theorem osLen : os.length = 67 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 3, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<67) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<67) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State2]
  by_cases h : i<4515
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4515 < 67 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4515) hj
    change Sat f (wantedMask (i-4515))
    rw [q]
    exact outGood f good _ hj
