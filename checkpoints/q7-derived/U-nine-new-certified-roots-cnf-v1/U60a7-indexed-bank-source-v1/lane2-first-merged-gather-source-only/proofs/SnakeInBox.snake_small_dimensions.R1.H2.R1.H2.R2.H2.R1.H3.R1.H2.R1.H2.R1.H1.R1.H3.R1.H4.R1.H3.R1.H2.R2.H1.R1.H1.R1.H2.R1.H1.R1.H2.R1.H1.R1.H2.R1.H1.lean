import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x1b94d37036807402200e002800c004, 0xdca69b800c004, 0x1bd703401940a004701c00c00520240100048010004, 0x65023805c014004, 0x22805401a007002a004, 0x6702d80a404e004, 0x6f5c08802400a0030010005, 0x6f5c0880350148064018005, 0x9401a005, 0x1a40d0986d01e80b8051806402a005, 0x1680a404a005, 0x3280a404a005, 0x11404a005, 0x9401a00ca03801800a404c005, 0x32812408a005, 0x5200d0065028012408c005, 0x28c06602b013808e006, 0x1b806402e007, 0x2b806402e007, 0x9c02e007, 0x11c02e007, 0x1b80a404e007, 0x11c04e007, 0xa4019c0b60580280124052007, 0x2b812408e007, 0x5302900cc034019c0b805002681280920440110048014008, 0x8c016007002000c8058028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x12805401a006a03001680a4032008, 0x35e9a9b0a403fc1c20df0340124032008, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0xa404a015006702d81600a004901800a4048008, 0x9402a00d003801800a404c008, 0x54028c0d005b01c00c005a008, 0x5200d00500248118088008, 0x5200d00580248118088008, 0x5200d00570280124088008, 0x5200d00580280124088008, 0x5200e206802c0124088008, 0x5200d0058028012408c008, 0x5200d006502c0134092008, 0x198e0248048014009, 0x16c052009, 0xb600b, 0xa603300b8050026812808800c, 0x53019806502d814009a00c, 0x4200d, 0x6200d, 0xa200d, 0xb6013, 0x5500e805c02c01540a4014, 0x4c806402e015, 0x4c80e4032015, 0x12a015, 0x4d807c03801b80c804c016, 0x5580bc05802b814808c016, 0x3b80dc04e017, 0x3b815c08e017, 0x12e017, 0x4c02180b6018, 0xcc03601700a004c8250110018, 0xcc03841b00b804c8250110018, 0x4b010007f83e41e40d806082e81700b70530264110018, 0x492018, 0x1c80d4052019, 0x69bb4260f407602e81640ad055029012408a02d80e4052019, 0x3c80e4052019, 0x5580f205e02b814806e019, 0x4c8164072019, 0x5500e805c02a8148088019, 0x3c8164092019, 0x2c00e0030816c092019, 0x920132019, 0x1a6c01d008803c01c, 0xcdd021803c01c, 0x337998d04f027003c01c, 0xcde663c03c01c, 0xb601d, 0xb601f, 0x62021, 0xa2021, 0x146023, 0x9702500a803c81a0052024, 0x6f5c0e806c0340194088024, 0x3280b4052025, 0x3280d4052025, 0x19408a025, 0x1b40ca025, 0x1d40ca025, 0x3380bc052027, 0x19c08e027, 0x1bc0ce027, 0x2a00b6028, 0x960062029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x7482e4152029, 0x960152029, 0xd603b01600ad055029011802c, 0xd0a679c15802c, 0x4ba02c, 0x5300ca05b028013408802d, 0xcc05181c40b602d, 0x97015a02d, 0x2b80b602e, 0x35c0f106782bc14602e, 0x82031, 0xa2031, 0x99016c068033, 0x2d00b6034, 0x1a40d0986d01e80b805902b4128034, 0x99016a035, 0x2ec07e03b81980ac036, 0xd20684c16c036, 0x3c81dc0ae037, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x342d9bb12e02a0082039, 0x25c12401e40c0039, 0x172039, 0x34dda3f0e0040017c0ba05c028008003a, 0x34dda3f06002e808003a, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0x17e03f, 0x53019806c02e0134094044, 0x5500e805c02c01540a4044, 0x2a8134092045, 0x328134092045, 0x328154092045, 0x1d40ca045, 0x18a045, 0x5580ec05e02c015c0a4046, 0x6b2353614e06701b80b6046, 0x1a9cd3683200b6048, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x3c81640aa049, 0x3c81640ae049, 0x3c81840b2049, 0xd646a6c29c0ce038819c0b6049, 0xb604b, 0xd646a6c19804c, 0x1c40a204d, 0xd646a6c19c04e, 0x3591a6d06603200b6051, 0xb6053, 0xd7a6b1c1a8054, 0x3c81d40ca055, 0xd7a6b741ac056, 0x1b2059, 0xba05b, 0xbe05b, 0x9704b016007001e40c205b, 0xd605b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6828413205b, 0xcc6838414205b, 0x1b605b, 0x1b9308083c41c205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x6d981d40e607203800d4060, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0340140060, 0xf004001c20dc06b835419e060, 0x9241c2061, 0x9601c2061, 0x36cc0ea05181a80cc064, 0x1d2069, 0x1da06d, 0xf804001e20ee0760340160070, 0x7883a4162071, 0x7883a41a2071, 0x7883b41d2071, 0x8083c41d2071, 0xa801e2071, 0x1ea075, 0x1ee077, 0x1b9307c01f80f8078, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0x32c0d604f026012e086, 0x146087, 0x8701a00b00500238118088, 0xcc03601700a004c8258128088, 0x12406601b00b8050026412c088, 0x11083841b40cd05d02d415a0a004f026412408a, 0x14608b, 0x8c41b80bc050027412808c, 0x33413a08d, 0x33415a08d, 0x33c15e08f, 0x146093, 0x7501e80dc06c0354188094, 0x6a8274132095, 0x6a82d4132095, 0x6d81ec0b805b82c814c096, 0x5b827c132097, 0x6b827c132097, 0x492098, 0x6c8354192099, 0x6c835c1aa099, 0x7083641aa099, 0x6e835419a09d, 0x70837c19e09f, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6b741760a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x7a01f00e907303901900a8, 0x4b20a8, 0x3c41620a9, 0x7883a41920a9, 0x7c83c41d20a9, 0x4ba0ac, 0x3e80fc07c03d41c80b4, 0x7c83d41aa0b5, 0x7e83d41aa0b5, 0x8841fc0fc07903a81b40ba, 0x3f41ea0bd, 0x7c83c41d20c9, 0x3c41a20cd, 0x7083741aa0cd, 0x3c41a20cf, 0x7f83c41de0cf, 0x3ec0fe07c03dc1cc0d6, 0x408115, 0x37ae119, 0x40a133, 0x37ae137, 0x422147, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae161, 0x40a177, 0x420177, 0x37ae179, 0x43a197, 0x45a199, 0x462199, 0x4381ad, 0x4581ad, 0x4621ad, 0x43a1af, 0x4381b5, 0x4581b5, 0x43a1b7, 0x4621c1, 0x4421d5, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4601e9, 0x4521f1, 0x4421f5, 0x43a1f7, 0x9704b0248, 0xa844ba249, 0x4ca249, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x3729a6f, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x37afa40d098a801aa09904a8144088005, 0xdc983e00f005b, 0xdc9e6f331a1e007883a81cc0e406c03340c005b, 0xf003c41b00d5068028c0c005b, 0x53019805b0280134092005, 0x19c0a302d8140092007, 0x4b010007603041700b5056828c14008c, 0x1580a805181c40b6059, 0x7883a014605b, 0xa3050816c072029, 0x8003f41d80d006782c015a0a3046016c072029, 0x2000ec05682a014608c03c81a00b602d, 0xf1054028c0e005b, 0x3e41d80e906c82b414607102d8124072029, 0x54028c0e206802d815409202d, 0x25805181c40b604902380b4052007, 0x3e415a0a805182640e206802d812408e02d]
def ts : List Step := [⟨0xf1054028c11805b024811805a005,44,0x218031003680cc00d8024802e00b30040003c00500ab01c4029003f00c30144049805600a101000280051812a01ca03f407f80df014e04a409380aa017002dc09a002400c003a001680b40266017c0470137⟩, ⟨0x3e41b00d505c02b41460a004c816c068018,19,0x41c087003f00e403400770071024002a406e80a400fe037809481270154020009300ac⟩, ⟨0xf907882b41500a304c82300b602d,63,0x10403a807d00c2018809e80c0017e04d40980000027804ec02580a2005c028c0538122024002a406d80e301cc029003f80de0252049805600b8016e02e803d8134011c026409c81270154047003580bb0270022c079004c00a802000288050025004a8072802400c003a001680b4017204dc02f8133⟩, ⟨0x7c83c419a0ad054028c0b602d,47,0x3b80388044003a00f809f00cb024002a406400cd01b4037006e80de025201f806180a2024c02b005080a0014602e4012006001d000b402f80990272022c079004c00a802000288050025004a809b80b40266039409380aa⟩, ⟨0x3e41e20cd054028c0b602d,44,0x1660088007000a000204e80150029026404fc047008b01e402ac071007e0186028809300ac01420280051804c00a80200028805001fa037c0538129024e02a8094012a01ca02d0099802d00c0017c0740137⟩, ⟨0x1e20cd054028c0b602d,19,0x4d806580ec02360108022812c0280009007300b4005a018002f80e8017402e409b8133⟩, ⟨0x14605b02380a404e025,10,0x580b30002017400b00a00156049805600e2⟩, ⟨0xd703c414606702d8118052027,13,0x6d00d8022802e005e0254039407f80df014e04a409380aa⟩, ⟨0x1f00f106682a014605b,70,0x4f80b2025c035404c804800b6016405981430284008c02a804501ce04b004e80980156038007080e201ca039803f00c30144028405000a30200040806f80a7016800b4030005f0170010806a011b00d003a00860109022a042808b810b00cc032c05c80dc016e04dc0998067024601fc06f0129024e02a80400126015802a406d0141⟩, ⟨0x1e20cd054028c0b6038,56,0x16601640a180250284008c01080ab01c401f806180a20142028005180fd01be029c05a002d00c0017c074010c0212019806580b901b802dc033812300fe037809481270154049805600a901b40504047008b01e40510099804c00a802000288050025004a80728137⟩, ⟨0xf106682a014605b,40,0x26201c403e804300f201ec0a280a501a80108065811b00ce01a00a08122024002a4092012501c80134061805100a0048c03f80de0252049c0550080024c02b0074005f017402e409b8133⟩, ⟨0x7602b414609902d80e4052019,33,0x9901dc00d403880bc017c011c01b804300880114051009d0130028c09300ac024002a406400cd01b4037006e80e501cc037808000df014e04a409380aa⟩, ⟨0x2980cc032816c09a025,5,0x8200b4016404e8093⟩, ⟨0x7882a014605b,51,0xbc004000c000a02cc0a400230042051c06a00420236019c034009500d402500a300b9026e0180016805f01d0027404980a90156038803f00c30144028405000a30254039407f00df014e048c03f80de0252049c0550080024c02b005a0133⟩, ⟨0x1e20cc051819c0b6029,72,0x9c033c0698040018c042008b00a5025c026c056803e0084026404800910092027004200170032027404980a00156038006180e101c4039005200fd016804b007580e6005800d0027811f0242048c03f80de00c803d40980000025e025007f00df0252049c05500a7024c02b0017008b0250025c0750149026604a8072804c00a802000288050⟩, ⟨0xf1066028c0b6029,56,0xf400080340042006200c80128069012201240a40030010a00ac059814a025e025c04a00a00156038807e80fe01be029c05a012c01d60398016008b01d40524099804c00a804a009500e5005c00d0027811f0242048c03f80de0252049c0550080024c02b00288050⟩, ⟨0x1e20a302d8140088029,63,0x13806780d3008003180840116014a026409680ad007c010804d808f0122012404e00270050028005580e00186038407100e4014803f406f80a7016804b007580e60058022c075004c00a804a009500e5005c00d0027811f0242048c03f80de0252049c0550080024c02b0028805000c80524099814b⟩, ⟨0x3c414606002d8164052018,52,0x9c033c0698040018c042008b0099013604b404780900138029008f8121024601fc06f0129024e02a809300ac011603a802600540100014402801280254039409600eb01cc01900a481330296029805680e00140038407100ab01c8010801f00c3⟩, ⟨0x78835414606502d8110052018,75,0x7c00b005800c60000038812b01a001000840116015c035c07a01200152029003f00a20142028c09600eb00c8047803280f3029601bc05300e4015002b407000a001c2038805580e6007c030c013014d011a053005a00fd01be029c016008b01d40524099804c00a804a009500e5005c00d0027811f0242048c03f80de0252049c0550080024c02b00288050⟩, ⟨0x3c414606502d8110052018,30,0x4d0083013205380a6809d0130040006f80a70252049c055012c01d60398046814c011603a80a4813300980150040005100a004a009500e5⟩, ⟨0x5500f206502d8154088019,4,0x134012004e8098⟩, ⟨0x1b5078835419e0a3030016c052019,72,0x1a201d406100f7008c036400f009b01ae02bc058012d022a04680878106021c043404f0098024002a406180db01ba03f408080df014e02d009600eb0058022c075004c00a804a009500e5005c00d0027811f0242048c03f80de0252049c0550080024c02b0028805000c8052409980f3014c039005400e601e8052c05680e00140038407100ab⟩, ⟨0x3c4146098033016c088029,75,0x3f0082001000e800ec01e00770178002400680030028007000d8120015201f806180a20142028c07c810500c801bc0298045004c012405a00fd005800b801a004f023e0484091807f01bc049805601510132054009600eb01cc040006f80a70252049c0a780b301c402800558096011802a8046814c011603a80a4813300980150040005100a004a009500e5⟩, ⟨0x2210f803c414606502d8110052005,71,0x2d807b00b501e0015807780bc00e2002400380060016048005480e3016803a4016002e0068013c08f8121024601fc06f01260158019005d811e00ca03cc0a58033015002b407000a001c2038805581510132054009600eb01cc040006f80a70252049c0a78096011802a8046814c011603a80a4813300980150040005100a004a009500e5⟩, ⟨0x1e20a3033016c088029,89,0xc701a601c403380c500b0015c01c009b003e006800c0016000600000a981080230045808a0113025a035c0a9009902a000980228049029e0298056808d00a601bc0a600a901c0032006680e101c8029003f00c30144028405180f901fa040006f80a7016804b007580e60058022c075004c00a804a009500e5005c00d0027811f0242048c03f80de0252049c0550080024c02b0028805000c80524099814b0166038805000ab⟩, ⟨0x7001e20a305001980b603701900a4032016,62,0x3e006e0102007c01c801502440480054807e0186028805080a301f600b001a004f023e0484091807f01bc019002c8000001c0498056002e018201e0022808702a802cc07100a00156012409600eb01cc022c075014900980150040005100a004a009500e5016804cc08280df014e04a409380aa⟩, ⟨0x3800f105182640cc05b01a00a4032015,53,0x3a003001d00aa8036014a027804c00a301c804040000126015800b803b80490168021c022812c01d6039808280df014e04a409380aa020601c007d00f8000800380430154011603a80a4813300980150040005100a004a009500e50166038805000ab⟩, ⟨0x5580b605802b8124032007,5,0x3a0024006004f0098⟩, ⟨0x1c0078828c0cc05b01a00a4032015,64,0xa4007000f8011002a01d00ab010301f0001003f00c30144028405180f9005800d0027811f0242048c03f80de010c016403b80b4010e01140828157009204b007580e6000000380aa00b301c402800558126015800b804580ea029204cc02600540100014402801280254039408080df014e04a409380aa⟩, ⟨0x52025006802c01240700290120084010007,5,0x160054007c0298052⟩, ⟨0x8c43e81d407c035c1aa0cd06202e014609904a016c06a019,31,0x3b407880ce01920360065004e01a601cc062811d01ac012c052805000a2038007200a4023e0484091807f01bc04a409380aa010004980560108⟩, ⟨0xf083c414606602d80a4032015,81,0x7501a2004401e801c02b40560088010f0232044408b01120226048005480db01ba03e4032014b0110026404300bd00ee021c082809b02ae04040ac8045009204b007580e60000003802c815401660388055802c005c00d0027811f0242048c03f80de011603a80a4804c00a8014402801280254039405a013301fa037c0538129024e02a803f00c30144049805600a1010002800518038⟩, ⟨0x52025006802c0124070029012005c010007,5,0x6f003e00a80098014⟩, ⟨0x492160030816c092019,2,0x58804a⟩, ⟨0x1e20a3033016c052019,68,0x2b604b400d015d01ac012c00e015c02b2026c0ab80450092038007080e400fc030c05100a1014603e407e81010204037c05a012c01d603980160034009e047c090812300fe0378094814b00b202640430127015400000070154011603a80a4813300980144094012a01ca02cc07100a0015602000538054024c02b0028002e⟩, ⟨0x3c414609f04c825c0b6007,37,0x7601120060048007501360348069809e01300480054810101be029c03f80de0252049c05501260158022c075004c00a802000288050025004a8072812c01d6052409980e6⟩]
def os : List (Nat × Nat) := [(316,0xf1054028c11805b024811805a005), (317,0x3e41b00d505c02b41460a004c816c068018), (318,0xf907882b41500a304c82300b602d), (319,0x7c83c419a0ad054028c0b602d), (320,0x3e41e20cd054028c0b602d), (321,0x1e20cd054028c0b602d), (322,0x14605b02380a404e025), (323,0xd703c414606702d8118052027), (324,0x1f00f106682a014605b), (325,0x1e20cd054028c0b6038), (326,0xf106682a014605b), (327,0x7602b414609902d80e4052019), (328,0x2980cc032816c09a025), (329,0x7882a014605b), (330,0x1e20cc051819c0b6029), (331,0xf1066028c0b6029), (332,0x1e20a302d8140088029), (333,0x3c414606002d8164052018), (334,0x78835414606502d8110052018), (335,0x3c414606502d8110052018), (336,0x5500f206502d8154088019), (337,0x1b5078835419e0a3030016c052019), (338,0x3c4146098033016c088029), (339,0x2210f803c414606502d8110052005), (340,0x1e20a3033016c088029), (341,0x7001e20a305001980b603701900a4032016), (342,0x3800f105182640cc05b01a00a4032015), (343,0x5580b605802b8124032007), (344,0x1c0078828c0cc05b01a00a4032015), (345,0x52025006802c01240700290120084010007), (346,0x8c43e81d407c035c1aa0cd06202e014609904a016c06a019), (347,0xf083c414606602d80a4032015), (348,0x52025006802c0124070029012005c010007), (349,0x492160030816c092019), (350,0x1e20a3033016c052019), (351,0x3c414609f04c825c0b6007)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 316 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2060f8877e3b91d70e547143871b18d5c6a63361680b2457c2b515489e848a23511808ac452227112888c444219109083441620910288083fa1f20f487903901ba0d706b034e19a0cc065432815c09384741d40e206d836012808403d012005a02200d806402e009 else 0x47da3dd1a88d3466a31117c8a8453224d10c882440210d058813402a010f7079b3c61dd4ec673c39b1cace027003571ab4d586ab3329900c7a6243059828c105f22f69788b9a5ba2af15209f44cc24f926892e49324891a88d246322c914488c44422010a883240d) else (if page<3 then 0x706b7d5be8dee6eab745b9edcb6e3b679ae6d50671b3759b8cb7656b2a590ac6162fb1698b2c53629311d888c4362030fd878c336133069832bee5e52eed760ba15bb2d095d2ae0545a9b14cca6453129714b6a595272895440a1c50da81d406a024fba7d5316910 else (if page<4 then 0x9e84f267793b39c84df66ab343963ca9653d293948ca023c11c08c5c62a2f713b897449a21310688142c215d0ab854c2a214d0a5852428a14109e84ec2720db04e816c0b204cffe7e73f35f74f9a7cb3e11ed4f56796bc8de24f0577c3acdd5cea174138d9c34e14 else 0xbd55ea6f517a5bd25e8ef3b799bcbde52f0d749b9ddc96dff6f9b495546aa154faa7552ea8d542aa0d502a7f53ea9e5466a27512a87d3f69f14f4a72537a9bb4dca6d5366979490a3a51ca8dd462a30d1828b9443a2150e2857421a0f4ff67c93dd))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 43, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 299) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg299 : ∀ k : Fin 1, 5720 ≤ seedRef (299+k.val) ∧ seedRef (299+k.val) < 5788 ∧ seedMask (299+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (299+k.val)-5720) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 299 ≤ i) (hi : i < 300) : 5720 ≤ seedRef (i) ∧ seedRef (i) < 5788 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5720) := by
  have h := origin6Pg299 ⟨i-299,by omega⟩
  rw [show 299+(i-299)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5720 ≤ i) (hi : i < 5788) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-5720) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5720+(i-5720)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-5720) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg300 : ∀ k : Fin 2, 5841 ≤ seedRef (300+k.val) ∧ seedRef (300+k.val) < 5899 ∧ seedMask (300+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (300+k.val)-5841) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 300 ≤ i) (hi : i < 302) : 5841 ≤ seedRef (i) ∧ seedRef (i) < 5899 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5841) := by
  have h := origin8Pg300 ⟨i-300,by omega⟩
  rw [show 300+(i-300)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5841 ≤ i) (hi : i < 5899) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5841) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5841+(i-5841)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5841) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg302 : ∀ k : Fin 1, 5899 ≤ seedRef (302+k.val) ∧ seedRef (302+k.val) < 5945 ∧ seedMask (302+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (302+k.val)-5899) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 302 ≤ i) (hi : i < 303) : 5899 ≤ seedRef (i) ∧ seedRef (i) < 5945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5899) := by
  have h := origin9Pg302 ⟨i-302,by omega⟩
  rw [show 302+(i-302)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5899 ≤ i) (hi : i < 5945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-5899) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5899+(i-5899)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-5899) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg303 : ∀ k : Fin 2, 5945 ≤ seedRef (303+k.val) ∧ seedRef (303+k.val) < 5983 ∧ seedMask (303+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (303+k.val)-5945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 303 ≤ i) (hi : i < 305) : 5945 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-5945) := by
  have h := origin10Pg303 ⟨i-303,by omega⟩
  rw [show 303+(i-303)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5945 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-5945) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5945+(i-5945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-5945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg305 : ∀ k : Fin 11, 6021 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 6059 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (305+k.val)-6021) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 316) : 6021 ≤ seedRef (i) ∧ seedRef (i) < 6059 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-6021) := by
  have h := origin12Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 6021 ≤ i) (hi : i < 6059) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh12) (i-6021) := by
  simpa only [show 6021+(i-6021)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt12 (i-6021) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6059, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs302 : i < 302
  · by_cases hs299 : i < 299
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs300 : i < 300
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs303 : i < 303
    · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin9Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs305 : i < 305
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 36 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 36, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh13]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State13]
  by_cases h : i<6059
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6059 < 36 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6059) hj
    change Sat f (wantedMask (i-6059))
    rw [q]
    exact outGood f good _ hj
