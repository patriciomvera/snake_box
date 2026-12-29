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
def ws : List Nat := [0x10e004, 0xe005, 0xcd1046013005801c0080010005, 0xc8044012005, 0xe804401a005, 0x16807401a005, 0x4400a0030010004401c005, 0x6bd023811806b035008203700e8064022005, 0x4ce14008c02000e204101e0064022005, 0x2300580208064022005, 0x69b02380c002e0078022005, 0x19d008c03841820a101c00dc022005, 0x8e018409a03c0100074028005, 0xd1f674049611c02e010407e03c01b8080028005, 0x6402a005, 0x7402a005, 0x6f5c0c20550208074032005, 0xdebebd33a024b079818408203801b8080032005, 0xb404a005, 0x1a6c08c03001740980480160074005, 0x10e831814c096047022010e006, 0x114831814c096047022010e006, 0x116831814c096047022010e006, 0x4400600200088038018008, 0x4400a0030010004401c008, 0x112009, 0x23802000e806802800c, 0x4700b803c010007402800c, 0xdd5e6881820bd030808002800c, 0x6f5c0d803c01800b404800c, 0xf806c02e00f, 0x11e00f, 0xd3603cc1d00e106c02a414c0a004401e0090010, 0x65d8120010, 0x34d8140060020008203c01d0080032011, 0x20808403e011, 0x308104042011, 0x1a6c02080e8062011, 0x388104062011, 0x122011, 0x1b807c032017, 0x2b807c032017, 0x2b80dc032017, 0x1f807c036017, 0x99c07e017, 0x12e017, 0x19a20cc03601700a004e824410e018, 0x6688130018, 0xd360300042019, 0x104072019, 0x3a81c00d80438180082019, 0x132019, 0x49601a, 0x92813601b, 0x19d0060828403c01c, 0xce8092c03c01c, 0x668813801c, 0x92c03e01d, 0x10407a01d, 0x3e81840ba01d, 0x69b04940f307003041520a604e824411001e, 0x674013c01e, 0x30810404201f, 0x2080fc06e01f, 0xa0030010004101e00e005e020, 0x14003f81c408203c01c00dc060020, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0xdd587f82000f3070830013e04101e00e0060020, 0xa001f40c204101f00e0060020, 0x50018008002080f8060020, 0xa003000fe06102080f006e020, 0xa0030010007f02080f006e020, 0xa0030010004101f00f0070020, 0x67401a00b805802641220880438184082021, 0x19d01258184082021, 0x142021, 0x1a6c10e036016e0b004c822010e028, 0x1a6c0d402e016e0b0052022010e028, 0x152029, 0xd3600e805c02c, 0x67f015802c, 0x10407a02d, 0x68f815c02e, 0x2080fc06e02f, 0xa0030010004101f00f0070030, 0x1a6c0388104074031, 0xdb03d817c0b805b82c810e036, 0xdb03d81700b7059029812c036, 0x4ce036, 0x104072037, 0x3f810407e037, 0xd3668fc17403a, 0x3f81f40f603b, 0xd2002b815803b, 0x17603b, 0x674049603b, 0x1f408203d, 0x17a03d, 0x5f810007f03d01b80bc03e, 0x17e03f, 0x4081f40c2041, 0x4081fc0c2041, 0x808304142041, 0x80830417e041, 0x92c182041, 0x6a68190048, 0x27e133092c1f404c, 0x6b1819c04e, 0x4fe04e, 0x3f81840be04f, 0x3f81c40de04f, 0x77833c18e04f, 0x4081840b2051, 0x7081840b2051, 0x35edac706b03500ac054, 0x4081840ba059, 0xd916bd41b405a, 0xd926bdc1b405a, 0x674049605b, 0x4081f40da05d, 0x1ba05d, 0xd9103cc1c0060, 0x998494060, 0x70837c1a2061, 0x8083841a2061, 0x70837c1ba061, 0x8083841be061, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0xdbf6c841d40e906482a40e006a, 0x36460f807501e00e406a, 0x34d806b, 0x1da06d, 0x1e2071, 0x1e6073, 0x6dfc1f0078, 0xdd587f02000f307082f013a07c, 0x6eac3f8100079837017807c, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0xe106803341780b805802a414c0a004e8244110087, 0x548244112087, 0x548264112087, 0x6482a4112087, 0x4f824411e087, 0x57824411e087, 0x25c11e087, 0x57827c11e087, 0x31c11e087, 0x6601b00b80500264128087, 0x10007f83cc1bc0b7054827c12c087, 0x26610e83a81cc0e405b82a412c087, 0x4f826412e087, 0x5b826412e087, 0x67832418e087, 0x6401600a00488238118088, 0x10e02c01580a004e024411c088, 0x64019a0b0050024411c088, 0x6401a00b0050024411c088, 0x6601b00b804c8258128088, 0x3300d8050026412c088, 0x6a01700b00548298148088, 0x3500e805802a414c088, 0x7201b00d00648318188088, 0x43a0ea05d02b815808a, 0x4420ea05d02b815808a, 0x34d808b, 0x56827412208d, 0x5e827413608d, 0x6e827413608d, 0x18c06602b013808d, 0x67817c0a004f826812c08e, 0x6781bc0be050027c12c08e, 0x8901dc0be05802bc14c08e, 0x8a41dc0be05802bc14c08e, 0x50827c13608f, 0x5f827c13608f, 0x50827c132091, 0xce80284132091, 0x60828413e091, 0x70828413e091, 0x708304142091, 0x19d0cd10384142091, 0x708344192091, 0x78834419e091, 0x1e6093, 0x8841e80bc05c02c8148094, 0x8a01e80bc05c02c8148094, 0x22106a0270130095, 0x274132095, 0x508274136095, 0x14a095, 0xdb03d817c0b805b82c814c096, 0x60828413e099, 0x8841f40be05e02ec16409a, 0x49609a, 0x5d827c13a09b, 0x5e828413a09b, 0x6e828413a09b, 0x5f828413e09b, 0x6f828413e09b, 0x92c13e09d, 0x30417a09d, 0x70830414209f, 0x1a6c06082fc15809f, 0x6082fc15e09f, 0x7f830417e09f, 0x7f83841be09f, 0x4001f20f607a03601820be05e02e01600a0, 0xe004001820be05e02e01600a0, 0x2b41520a5, 0x17a0a5, 0x6a01d00b805802b41520a6, 0x10007c83a01b00bd05c02c01520a6, 0x21c07c83d81d00d805c02c01520a6, 0x69b01720a9, 0x7883a41920a9, 0x7c83c41d20a9, 0x68f815c0ac, 0x7c02000f107703a01a00ad, 0x3dc0fe077839819c0ae, 0x1e60b3, 0x4ce0b6, 0x7e02000f907b03d01b00b8, 0x67404960bb, 0x3fc10007f83cc1bc0be, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083e41e20c1, 0x8083f41f20c1, 0x1c407203501980c5, 0x38c0e606b03381900c7, 0x7483441920c7, 0x77837c19e0c7, 0x26607d03c41a20c9, 0x27e133092c1f40cc, 0x3dc0fe07803bc1cc0ce, 0x4fe0ce, 0x8083841be0d1, 0x1e60d5, 0x1e60d7, 0x1e60db, 0x3f810007e83e81d80dc, 0x8083fc1de0df, 0x9984940e0, 0x1e60e5, 0x1e60e7, 0x8083c41de0e9, 0x34d80eb, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6c8b58e0f3, 0x8083fc1fa0f9, 0x37ae111, 0x37ae119, 0x37ae11d, 0x37ae141, 0x37ae17f, 0x44218d, 0x438191, 0x452191, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43a19f, 0x44819f, 0x45019f, 0x45a19f, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4581b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4421c5, 0x43a1c7, 0x4521c7, 0x4601c7, 0x4521c9, 0x45a1c9, 0x43a1ef, 0x4521ef, 0x4481f1, 0x4381f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x4381fd, 0x4421fd, 0x4601fd, 0x43a1ff, 0x4401ff, 0x4481ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x34d9a41, 0x358da9b, 0x364bb23, 0x37adbab, 0x69b01e60f107083601520a604401e0090010, 0x7c83cc1b00c905802a414c088, 0x33a026612586401f40e1058022010e010, 0x1a6c08c03cc15204101c0080032016, 0x3757a6c11803cc1e00e907083601900b80240104070020, 0xd90e9b01e60e106c02a414c0a004882200f00600240104070020, 0x34d824b0db04702300f305c029813009003c0180090041, 0x4620da06c02e81700a004d8264110087, 0x1b607b03041700b7059029813e087, 0x36400f3, 0xe407101e60e806c032418c088, 0xdd569b01e60d805482980f0048, 0xd36092c36c14008e04601e60c005c029813009003c012006e030, 0x6eaf4d824b0fe03cc1c20c003c01680b205602400e006c0300100050022008, 0x19d01258104042011, 0x1babd3607f03f00f307803701b00bc05c02040f0041, 0xdd5e9b046010007983801b00bc05c01e00ba01d, 0x37561fc08003cc1780610208074022005, 0xd3603cc1b00b105482980f0048, 0xd3602e816c036, 0x69b01e60d805f02e81700b004c822006c028, 0x69b01e60d806082a414c078024010403e011, 0x1d40c105e82e01600a9053024410e041, 0xd3602d8158036, 0xd3603cc1b00c1054829814009c03c012008201f, 0x3757a6c07983601820b705802a414c0a004e824408201f, 0x1a6c08c03cc1c20d805e02d815a0a904e810404001f, 0x1a6c08c03cc15204101b808003e019]
def ts : List Step := [⟨0x69b01e60d806082a414c0a003c012008201f,44,0x14c03b004b808f014202e80a3812c021604a00890110021c00b80af005a02b405740100143007c03e803d80e102b8056c07a80fb020a05080a70069012005640108158027604f009e815501b4023805e00fe⟩, ⟨0x34d80f306c03041520a603c012008201f,19,0x518014003100b200bc07d00b5017001300af802102b001a409d813c027a04140a1014e⟩, ⟨0x1babd3608843f80f306c03001520a104e810407c019,35,0xc803280b901140084046802500920108029005101aa02f406480c1019003f809d813c01fe038004700bc01b4041c0a100c6027c017003000e301ca04f40180031⟩, ⟨0x6eaf4d826607983601800b705802a414009d048810407c019,43,0x228032808d0158012404f00520128014406e80d501ac00c802701450120009c080804f01b4041c063013e00b8018007180e5027a042808b8135013400b40a30030006204140a100fc01f6023805e00fe⟩, ⟨0x34d80f306c02a414c078024010403e019,53,0x7100640118003015000060094009802102c4058408f013500b002680ab005900560078014802d02bc05180188030001c00cc07f013b01f603f008000e00000023805e00da020804140838142029c055401a006000ee038c01c003901ca058009e013d⟩, ⟨0xd3603cc1b00ba05c02c013208802080fc05001f,3,0x55c01f8064⟩, ⟨0xd3603cc1b00ba05802a4132036,12,0x1340270026815600b203f807d80fc009e024404700bc⟩, ⟨0x1a6c10e85001e60d806002c01520a604c825812807802080f8070020,52,0x1da02ec0410015014202000440094016a0388010808d00ac0094024804200a4014405380d5014a0290099811a0216044408800a201fc02a4042013b0278021c07b00fc01fe040000080000298036809f005c00c0038c072813d0122023805e0129⟩, ⟨0x3757a6c13303cc1b00c005c02c013a099048823811007802080f8070020,34,0x24815200a402ec02880f3015802a805580f1013c0280050810b022004dc09a0098029402d407b8101011c02f00838142018c04f802e006001c6039409e80c0⟩, ⟨0x33f80f305c02c01520a604a022008203d,9,0x11a017c029006a805100a4018807f80e0⟩, ⟨0x3757a6c07983601800b0054829813a09903c010407c020,29,0xe102ce027004a8166021a026005a8021004a010809d813c020e05080b400c00122023805e013e00b8018006d005a02ca038c072813d⟩, ⟨0xd36099849619007983441980b004401c00c0010,16,0x1760204079807a01e2051407f0084010e040404700bc004204ec09e013d⟩, ⟨0x1a6c12588a438c0f307483441980b0053026411c0880380180090010,25,0x81020402ec0a000ed00d403b800a809c01c205a807f0084010e03d807e00010000023805e0021027604f009e810b⟩, ⟨0x1a6c07983601520a603c012008201f,60,0xaa054802b008602d602b004f00a00142025005380d501ac0294052011a021604400868137026804ac01080980294008c025804c02d201680b4016502c80300048802f02c604f801c005c0072038c03000c601ca058007f00a9027604f009e80f7011c02f002780da020e05080a70155⟩, ⟨0xd36092c43a1900c602c015809f044021c082021,15,0x2b404f00a0012c008405381510198038c07f00a9027604f009e804c⟩, ⟨0x34d80f306c02c01520a604f8264082021,36,0x94008403e802401f401ec06a00e1019e052c072816d01aa035805201270234042c084811d02220440087010d0146013009d813c027a040007000da0122026c04700bc⟩, ⟨0xdd5e9b01e60d806082c01520a604f82640f0041,55,0x94010805e0082024c04b0061011802bc045808001d201fc07400e701cc016806a015a019e03e803d80d501ac0384052014b024e046808e81130222044008680a3018801a409f80fe010804ec09e013d010e0400070014c01b4041c0a100910136023805e016e⟩, ⟨0x1babd3603cc1b00b0054829814009f04c81e008201d,47,0x54c06900f9015e02300580096001a016c03200a702cc035406100d601480468089810f022004340a500a301fc02a407b80da020c041c0a10091013605b8063005c00c000e80078000011c02f002d016501c603940b7813d⟩, ⟨0x6eaf4d80f306c02c01520a604c81e008201e,46,0x4580f8026c01e00428139003a004807200500118023402a005b00f2010c02100040014009401080ca019602d00b8005a0074059401b80e300c00318072816f02dc04ec09e01010000023805e0106020e050801e813d⟩, ⟨0x1bd7d7a69b04960f306c028413e04101b808003a019,17,0xb700640084008800701fc04ec09e013d01ea03d8000008e017804140830031⟩, ⟨0x1a6c08003cc1b00c00548298142078024010406e020,42,0x5b80320292011c04600e402700488098813401c4020c03a817201fc021004380f701fe040004700bc01b404140830107028400bc0b88155029c04f003b803a006e032c06500c601ca00f40b6013d⟩, ⟨0xd3604001e60d806002a414c0a103c0120082020,60,0x16202a007900db01aa027405280a4002c024803501400204020c071012f0262045c0908120023c026404d005702ac01640b980fe0152021004380fb01f803fc08000e00002000004700bc01b400b40a30031005e05c40aa813c020a05080a700e30164032c06500c601ca00f40b6013d⟩, ⟨0x8a419e0be05802bc14c096047022010e04f,5,0x70002a02c40008000⟩, ⟨0x69b01e60d806002a414c0a103c0120082020,68,0x206020c0460075009005c80ab00c3024005d4079806d011601ac01d800c0064006c05b8090000a00b0010805300a001240110040011a05d006500b201fc021009d808701ee040008080e001b40418083803d001c000004700bc005a0518018802f02e2055409e010502840538063007700b80180071803a006e03940b6013d⟩, ⟨0x1a6c0db03cc1b00c005482981100780300120082020,21,0x1480064052407f008e0178053006d0105020c0508018802f02e205b00aa814e027804f40728176⟩, ⟨0x1a6c0db03cc1b00c00548298110078024010406e020,35,0x5000350073028801d8041814100ea0044008017701fc021007a808701ee03d8000008e017801dc01b80e500540518018802f02e205b00aa813c027a04140a1014e⟩, ⟨0xd3606d81e60d806002f81520a603c0120082020,30,0x12814f004202400bc0156018604ec08000e0011c02f006d0106020e00b40a30031005e05c40b60155027804140a1014e00c0038c072813d⟩, ⟨0xdd5e9b03fc0f306c0300152098044810404001e,29,0x32008801d0046800a0044009401080020120006407f013b0000023805e0105020c041c0a1003d006200bc09e0060007400dc072813d⟩, ⟨0x69b01e60d806002f81520a603c0120082020,68,0x2a4008806d8079004203b4077801b013e005405780050162025802880a801aa035805280a402f404e809881160254046809b011f023a0484090011e02f203f8054813b01ec03f000080da020c041c0070000011c02f00168146006200bc0b88155027804140a1014e019800f401d003702d804f802e006001c6039409e8176⟩, ⟨0x69b036c0f306c03001520a603c0120082020,33,0x5802ac05e008000e001b400b40a3010501c602400108025008401900bd8031005e05c40aa81070284053801d003702d80180072813b027804f404700bc⟩, ⟨0x34d80f306c03001520a603c0120082020,36,0x1aa029004f811a023a04800be00900042009402100b300c805ec0bb003a019800dc03000c601ca04ec04700bc01b4041c0a1003d006200bc0b8816c02aa053809e013d⟩, ⟨0xd36092836e0f306082c01520a604b024411001e,24,0x1e800f005780d40142027c05b0093011c02f008581160242048c08e80d6019e0354052011a0240036801e813d⟩, ⟨0x7b82020ef07483981be0c7,4,0x1e403f407c80ef⟩, ⟨0x1a6c12508a444219e08e04041e60e905f02c01580a6050027c12c08e0440080028011,21,0x4003400e006380a8016205fc01a80af002a02b807f00a9027804f407e00010000023805e012f⟩, ⟨0x1a6c11084401e60be05e02b013e08f0208080022008,20,0x800e000b80c7018a0094054005e012c007c09f80fe015204f009e810101c0000004700bc⟩, ⟨0x69b0494229110870033c11c07983a41820bc05c02c01580a6050027c12c08e0440080028011,3,0x60006a00cf⟩, ⟨0x3757a6c0db83cc1b00c105802a414c088020808003c019,41,0x3202a800d8067006703040604001802102fc033c06a80d6014a02900918116023404d808e81210240047807f013b027803680820106007a04f40070000011c02f00168146006204140a10069⟩, ⟨0x34d8100079836017c0bc054829811c08803c0120082020,64,0x4c0104010806101040568050808c011401a806a807c01a401f80a000a5014802bc081010c026c046408980830110049c09201250246034c06a00fe010804ec04380ff0298041c0168146006204140a1007b019c03e8070814b030600bc0b8813c02aa053806d008e01780380080006902fa00f40b6013d⟩, ⟨0x3757a6c08083cc1820be05b02c01520a604f825811c08803c0104070020,37,0x41004c056801080d5014202900858119022a045003080af01160200046007f00fa03a007380e601d203f8042013b027804f4043814c01b4041c0a1007b019c03e80708069⟩, ⟨0xdd5e9b01820bd05802a414c0870308104040014,12,0x8008401c001c02b2033407f013b027804f400000da⟩, ⟨0xd3603cc1b00be054829811c08803c0120082020,29,0x184030a00b40a30031020a05080c3007b01c2052c0c1803d01b40380080006902fa0038017817102d804f009e800002aa053804700bc⟩, ⟨0x69b01e60d805f02a414c08803c0120082020,53,0x8001ce039806a01260234029006a805e004c009400c00720012000c0108093012c007c0c3813f01fc021009d8087029804100828142019c03e80c3007b01c2052c0c1803d01b40380080006902fa0038017817102d804f009e800002aa053804700bc⟩, ⟨0x1b7ed3607203880f306c032415209f0478220082031,14,0x13008200420534049809701fc021009d813c027a023805e014c⟩, ⟨0xd3609983e010007c03cc1dc0c905682a40f0070,10,0x6f00f00104020007f0084010e04040a60088⟩, ⟨0x34d80f306c02a414c08803c0120082020,79,0x18c02e806f00ac0628037006c01be027400a018900d4050008100450106022004480e2017e04c0099012d017a04d8094012e0232046808d8118022e029003300d50118033c06880d000d001900c4018601f401ec070814b030603f804200f5010e03f007f810001c0000406d0107021000f40070000011c02f00168146006200bc0b8816c02aa04f009e810502840538034817d⟩, ⟨0x6c8f4d811807c83cc1b00c105802a414c09f02080e0062011,32,0x1a6002c07d00cf02ac038406b814b0238047409a00d901b0038806e00ea0102017c013002501fc04f4042008701fe04000700000011c02f006d0069⟩, ⟨0x34d824a08c03e41e60f106c03041600a9053027c070011,24,0x16034c07d015a019e038406b814b0238047409a00d901b0038806e00ea027a03fc08000e00000023805e00da⟩, ⟨0x6eaf4d810007c83cc1b00c105f02c01520a604f8104040014,17,0xd3019c061807d007b01c2052c091013401c403fc08000e0011c02f006d0069⟩, ⟨0x1bab08083e41820710208064022005,11,0x184004008b01f403ac073808d020a041c0a10069⟩]
def os : List (Nat × Nat) := [(351,0x69b01e60d806082a414c0a003c012008201f), (352,0x34d80f306c03041520a603c012008201f), (353,0x1babd3608843f80f306c03001520a104e810407c019), (354,0x6eaf4d826607983601800b705802a414009d048810407c019), (355,0x34d80f306c02a414c078024010403e019), (356,0xd3603cc1b00ba05c02c013208802080fc05001f), (357,0xd3603cc1b00ba05802a4132036), (358,0x1a6c10e85001e60d806002c01520a604c825812807802080f8070020), (359,0x3757a6c13303cc1b00c005c02c013a099048823811007802080f8070020), (360,0x33f80f305c02c01520a604a022008203d), (361,0x3757a6c07983601800b0054829813a09903c010407c020), (362,0xd36099849619007983441980b004401c00c0010), (363,0x1a6c12588a438c0f307483441980b0053026411c0880380180090010), (364,0x1a6c07983601520a603c012008201f), (365,0xd36092c43a1900c602c015809f044021c082021), (366,0x34d80f306c02c01520a604f8264082021), (367,0xdd5e9b01e60d806082c01520a604f82640f0041), (368,0x1babd3603cc1b00b0054829814009f04c81e008201d), (369,0x6eaf4d80f306c02c01520a604c81e008201e), (370,0x1bd7d7a69b04960f306c028413e04101b808003a019), (371,0x1a6c08003cc1b00c00548298142078024010406e020), (372,0xd3604001e60d806002a414c0a103c0120082020), (373,0x8a419e0be05802bc14c096047022010e04f), (374,0x69b01e60d806002a414c0a103c0120082020), (375,0x1a6c0db03cc1b00c005482981100780300120082020), (376,0x1a6c0db03cc1b00c00548298110078024010406e020), (377,0xd3606d81e60d806002f81520a603c0120082020), (378,0xdd5e9b03fc0f306c0300152098044810404001e), (379,0x69b01e60d806002f81520a603c0120082020), (380,0x69b036c0f306c03001520a603c0120082020), (381,0x34d80f306c03001520a603c0120082020), (382,0xd36092836e0f306082c01520a604b024411001e), (383,0x7b82020ef07483981be0c7), (384,0x1a6c12508a444219e08e04041e60e905f02c01580a6050027c12c08e0440080028011), (385,0x1a6c11084401e60be05e02b013e08f0208080022008), (386,0x69b0494229110870033c11c07983a41820bc05c02c01580a6050027c12c08e0440080028011), (387,0x3757a6c0db83cc1b00c105802a414c088020808003c019), (388,0x34d8100079836017c0bc054829811c08803c0120082020), (389,0x3757a6c08083cc1820be05b02c01520a604f825811c08803c0104070020), (390,0xdd5e9b01820bd05802a414c0870308104040014), (391,0xd3603cc1b00be054829811c08803c0120082020), (392,0x69b01e60d805f02a414c08803c0120082020), (393,0x1b7ed3607203880f306c032415209f0478220082031), (394,0xd3609983e010007c03cc1dc0c905682a40f0070), (395,0x34d80f306c02a414c08803c0120082020), (396,0x6c8f4d811807c83cc1b00c105802a414c09f02080e0062011), (397,0x34d824a08c03e41e60f106c03041600a9053027c070011), (398,0x6eaf4d810007c83cc1b00c105f02c01520a604f8104040014), (399,0x1bab08083e41820710208064022005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 351 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x23f91e88ec47122d914089244521490a08403ef1ee0efc7723b01ce0e406fc3781b38d906c43611738b545a62be15b8ab455229f141099842820a10308083aa16d0af848023e11c07583601760b505482a01480a0049021010007e03c01cc0d60640278118048022 else (if page<2 then 0x491248123891b48624111b28d546422e116e89d42820d506882841120750248113f01e3ce8e74639e9cace546f13709b6cda86cb3649b1cd7e6b432d9958ca66463209808bde5dd2ec96dcb545972c91568ab24e0267933495a4aa25492989464a22509280936499 else 0x615306d832c0f5f42f897a2bce5e5af2978abc25cd2e65712b885c1adfd6d8b6b5b52d81688b2c595abc55d8ae75722b815aead5569ab35582a9f54f2a6952ca9453fa9ed4f4a7853ba9b54d4a65521a8a9424a0f505a8214089e94e526dd3509a14c4260530097e)) else (if page<4 then 0x7b33d5de8ef4179b3c71e2ef0b7833bc9dcaeca75abad1d42e82736b995cc0e5271fb8f1c74e3971c38ddc6ae2270737e9bbedd96cf3641af4d736b1b571a4ad24691b471a22ce8673b38d9b0cd2668333d970cb464e326d930c9764ab24990cc6f622b0dd866c30 else (if page<5 then 0x8a5c52228d14089f44c626112f89744aa253122890c48223b113887442e19b0cc864431a1870be85dc2ea1730b885bc2c215f0ae856c2b21570a4851c28a1430a084fc24612108f846c2020ff07e83ec1f20f7074839c1c20cb0577ed3e99f32f8c7ba3daded0f67 else 0x47963c91e38f047763b51d98ea474638b1b98d846be35d1a98d0c68233919b8cc465e32d1958c6462a3011758b745a62bd151))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 3, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4458 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 323) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg323 : ∀ k : Fin 13, 4458 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 4515 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (323+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 336) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg336 : ∀ k : Fin 15, 4515 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 4582 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (336+k.val)-4515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 351) : 4515 ≤ seedRef (i) ∧ seedRef (i) < 4582 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4515) := by
  have h := origin2Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4515 ≤ i) (hi : i < 4582) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4515) := by
  simpa only [show 4515+(i-4515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4582, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs323 : i < 323
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs336 : i < 336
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 49 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 49, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<49) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<49) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State3]
  by_cases h : i<4582
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4582 < 49 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4582) hj
    change Sat f (wantedMask (i-4582))
    rw [q]
    exact outGood f good _ hj
