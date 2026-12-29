import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x83408802400a0030010005, 0xdeb89700a002d0100038010005, 0x82408802400e8064010005, 0x361411806b03500700370100064010005, 0x6f5c09e04d0178080010005, 0x8340aa04d01a8090010005, 0x4a01500790148098010005, 0x7401a005, 0xb401a005, 0x41204401680a4028005, 0x37ae06502680a4028005, 0x92042204d02480d4028005, 0x1a807402a005, 0x2a807402a005, 0x2a80d402a005, 0x11402a005, 0x36140d4066017403a005, 0x4a015006701c00a4048005, 0x1680a404a005, 0x1a80a404a005, 0x1a80b404a005, 0x12400d404a005, 0x9401a007003501800a404c005, 0x4a00f206701b80b4052005, 0xa802500a803400e0052005, 0xd850330098005, 0x22c05600f006002e006, 0x114831814c096047022010e006, 0x8440a00300100038018008, 0x8440a002f010007c018008, 0x6f5c0e204f0178080018008, 0xa802500d8068032418c0b8050026412c08e04380a4030008, 0x15008003401040780380148090040008, 0x4a015006801c00a4048008, 0x8540b803c010007402800c, 0x11a00d, 0x4b815c07f03380dc05e00e, 0x7c02e00f, 0xcf3050018008002080e005a00f, 0x13c05e00f, 0x11e00f, 0x13405a01f40f203801a80b4048014, 0x13409902d007803801b00d4048014, 0x9a02d00e803c01c00d4048014, 0x13405a01e40ca03c01c00d405a014, 0xf403a015, 0x3a80d4066015, 0x66014009904b021c0b2015, 0x40a07601f00dc04c016, 0x4c8164032017, 0x2c815c08e017, 0x1a3e0cc036017008804380e4052018, 0x1a9a0cc036014009604a022010e018, 0x11883601700b5050026410e018, 0xcc036014009904b0250110018, 0xcc03601700a004c8258110018, 0xcf306601b00b805b82d4110018, 0x492018, 0x4c8164072019, 0x3c8164092019, 0x2c815c0aa019, 0x3c81640ae019, 0x3535a120a002c4100019, 0x920132019, 0x679813801c, 0xd4d050018008003e80e004001d, 0x2080f405a01d, 0x2080f406a01d, 0x4900c0030010407a01d, 0x3e810407a01d, 0x13a01d, 0x35340f302080f406a01e, 0xcf3028813c01e, 0x50018008002080dc05201f, 0x2080fc05e01f, 0x2080fc06e01f, 0x679813801f, 0x13e01f, 0xa0030010004101a80b4052020, 0xa0030010007d02080d4052020, 0xa003000fe07102080e005e020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x50018008002080f8078020, 0x9a02d00e803c01c00d4064024, 0x361413404e826412a07901e00e006a024, 0x8340e806c0340194088024, 0x14a025, 0x9b01e40ec03e01b80d4064026, 0x8140ec06e034019c08c026, 0x3380bc052027, 0x3380dc05e027, 0x3b80dc066027, 0x14e027, 0xd4d02a010e028, 0x5c02a410e028, 0x6a01e20c90548298148028, 0x6798150028, 0x6798162028, 0x4b2028, 0x2080e406a029, 0xbc02000f207603a01a006a029, 0x2080e406e029, 0x3c81a40ca029, 0x3c81a40ce029, 0x3c81c40d2029, 0x36160fe07e01e40d2029, 0x7482a414a029, 0x960152029, 0xd4d06b01d80b0055029011802c, 0x6a683580ec05e02a814802c, 0x6a6815802c, 0x4ba02c, 0xcf3050018008002080e005e02d, 0x2080f406a02d, 0x3e81b40ca02d, 0x114834017a0ad050023811002d, 0x56829411a02d, 0x5682ac11a02d, 0xa804c8258124033009c02e, 0x34241ae07582a410e02e, 0x6b817c0af055029811c02e, 0x6b81dc0af055029811c02e, 0x6b81dc0be057829811c02e, 0x6b81dc0be05782a811c02e, 0x6a6815c02e, 0x2080fc06e02f, 0x3f810407e02f, 0x3f81bc0ce02f, 0x82031, 0x4c806c033, 0x6d01e60b805a82b4128034, 0x6a683680f305e02e0148034, 0x68f8168034, 0xd4d6900168034, 0x4ca034, 0xcf3050018008003f8104070035, 0x3e810407a035, 0x3c81d40aa035, 0x3c81d40ca035, 0x3e81e40ea035, 0x99016a035, 0x68f816c036, 0xd4d690016c036, 0xd85e7981cc0e402080fc07a037, 0x3f810407e037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x5e010007903b01d00d0038, 0x9240b2039, 0x172039, 0x17a03d, 0x81410007f03b01b80bc03e, 0x17e03f, 0x6a68180040, 0x2e81640aa045, 0x18a045, 0xd6307201d00d8044021c09c048, 0x1b0a0e403601a00c4044021c0ac048, 0x6a68190048, 0x14409a049, 0x3c81640aa049, 0x3c81640ae049, 0x3c81a40b2049, 0x4c825c06001e40b2049, 0x192049, 0x2b807c03001740a804c, 0xa804c8258124023c10e04c, 0x7301d80e1066832813a04c, 0x6b1819804c, 0x14409e04d, 0x6a68452148064029813e08804381e40d004d, 0x6b1839c0eb06f034010e04e, 0x6b1819c04e, 0x3f817c0ae04f, 0x3f81bc0ce04f, 0x7081840b2051, 0xd630330190051, 0x6c281a8054, 0x3c81640ae055, 0x6c281ac056, 0x3c81840b2057, 0x3c81dc0b2057, 0x3c81d40d2059, 0x1b2059, 0x1ba05d, 0x9904b824807883841b80d805f02f0132060, 0xf003841bc0dc06c0340140060, 0x26412e0920180060, 0x8083841be061, 0x9601c2061, 0x9941c2061, 0x1b9203901a80cc064, 0x2020f107081e00cc064, 0x1d2069, 0x1b9205881c80e006a, 0x1d606b, 0x37ac06b, 0x3e00f107583a01a0070, 0x542070, 0x8083c41de071, 0xa801e2071, 0x1d6073, 0xdeb03f81f8073, 0xf807581f80f8078, 0x1bc007e03e00f8078, 0x1b9308083c41c2078, 0xdc983ac0fc07c, 0x1bd607f03f00fc07c, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0x3724086, 0x1c20d806802e016a0b0056828013a09904b0238110087, 0x264112087, 0x116087, 0x8a41a00b0050025c118087, 0x88c1a00af0548280118087, 0x114838419a0ad054828011c087, 0x25c11e087, 0x27c11e087, 0x11083b01780b0056829011e087, 0x2bc11e087, 0x31c11e087, 0x33c11e087, 0x126087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x31c12e087, 0x6d817c0b705902a4132087, 0xdb03d817c0b805b82a4132087, 0x7201e20e70708324132087, 0x146087, 0x5b82bc14e087, 0x7201e20d806b8324152087, 0x6b832418e087, 0x7201d00d806b8340192087, 0x8a41a00b00500238118088, 0x118834015a0a9050027411c088, 0x11483c419a0b0056828011c088, 0xcc03601700a004c8258128088, 0xcf309203300d805c026412c088, 0x221070833416a0ad04f026412408a, 0x2b413a08d, 0x5682ac14a08d, 0x10e83e01cc0c705f02e016e0a6050027c12c08e, 0x8741bc0be050027c12c08e, 0x8a01bc0be050027c12c08e, 0x8b41bc0be050027c12c08e, 0x8c41a00ad054827413208e, 0x7501b80d806a8348188094, 0x3a80f306c035419a094, 0x7501e80dc06c03541a4094, 0x3a80f306e03601aa094, 0x5a8274132095, 0x6a82d4132095, 0x6d81ec0be05b82c814c096, 0x6d81ec0be05c02dc14c096, 0x6d81ec0be05c02dc164096, 0x384142099, 0x5c82d4152099, 0x5c82dc152099, 0x5c82dc16a099, 0x679813c09c, 0x13e09d, 0x5e82d415a09d, 0x7083741aa09d, 0x70837c19e09f, 0x70837c1ae09f, 0x6a01e20c905c02a414c0a4, 0x5a82b41520a5, 0x4b20a8, 0x3c41620a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x6a81580ab, 0x1d60ab, 0x4ba0ac, 0x3c41620ad, 0x6c81680b3, 0x1e60b3, 0x4ca0b4, 0x8083c41c20c1, 0x1d60cb, 0x5401f007883ac1d00d0, 0x3c41c20d1, 0x7481ac0d3, 0x1e60d3, 0x3ec0fe07c03dc1cc0d6, 0x8083841be0dd, 0x45810107903c41d40e1, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0xd7a84041e20e1, 0x1bd6d8584041e20e1, 0x1d60e5, 0x1e60e5, 0x1d60e7, 0x1e60e7, 0xa842020e9, 0x22107f03f01e40ea, 0x22807f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x1ea0f3, 0x1ee0f3, 0xdeb6e4c1fc0fc, 0x41a117, 0x37ae119, 0x41a129, 0x422129, 0x37ae129, 0x42212f, 0x41a133, 0x41a135, 0x41a137, 0x408141, 0x410141, 0x418141, 0x420141, 0x428141, 0x432141, 0x37ae141, 0x41a149, 0x42a15d, 0x41a179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x4521a9, 0x4521ab, 0x4521ad, 0x4521af, 0x4581af, 0x4501b3, 0x4421b5, 0x43a1b7, 0x4501b7, 0x4581b7, 0x4521c9, 0x45a1c9, 0x4421cd, 0x4521cd, 0x4521cf, 0x4601d3, 0x4421d5, 0x4501d5, 0x4601d5, 0x4601e1, 0x4521f1, 0x4501f7, 0x9704b0248, 0xa844b8248, 0x9744b2249, 0x4ca249, 0x9944b8258, 0xa804b8258, 0x542265, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3725b0b, 0x21003f01f00e406a, 0x20503f01f00e406a, 0x6c2819c04e, 0x67983300d805c02d410e018, 0x3535a3f, 0x52009, 0x3724004, 0x10c02000f8071034019c09a02d, 0x6a6803c01c, 0xd4d050018008001c00dc06a029, 0x3539a41, 0x5c02a410e028, 0x6a68180021, 0x6e48170028, 0x1bd607f03f01f0078, 0xfe07e030015008003c810407c0380148090040008, 0x1010788384130059, 0x2020f107081e40b2039, 0xdebeb1849022c0e706d835c101078838415809604380e4052005, 0xdebec284582290e606d82020f107082b415209904380e4052005]
def ts : List Step := [⟨0x36141ce07583841b00d005c02d41600ad04c825810e04e,13,0x10a01ae043807100ae02ea041806c016c02da05dc0b70170⟩, ⟨0xdebec284c825812408a41e20ad050022010e04f0178080010005,10,0x5480f20192006c0100006023200280390165⟩, ⟨0x6f5f61426412c09204520f107583841b00b805b82d415a0990438080010005,17,0x7c01d8038003f8188030e045c0998120020c03600b7017002a405740728119⟩, ⟨0x10107883840b2039,59,0x11002a8042013604040828085023604d4098018900e405940890186030a03940ab015d02a4056c0aa8090010e02240a7014a029a052c0b6006800cc00d40b6809c02fe05dc0b7017802e003600a3018002f205c806b018101a0061004b803c013002e806a8128024e049808e8183⟩, ⟨0xd4d69004901b608083d81c20d806002e016409904b021c07e03d,20,0x17e03e406f0046009405ec02680910294041401c810601d6036004e016c02da05dc04d8041⟩, ⟨0x19e611483401600ad050026412e087,4,0x1ec042806d00e4⟩, ⟨0x6a684520d005802b414009e044021c08203f,11,0x38003f80f0009803d8025010a01d605b00b68177⟩, ⟨0x353424811486d82020f307883841b00ad04c821c07e03d,27,0x44808380c0010e01180248042009e042c0c6818b03180464090017d02de05c4094810601b0027008e816c02da05dc09a811b⟩, ⟨0xdebea684902290db04041e60f1070821c0b2029,24,0x17c02c80448003005001400388118031c02e80c1800002d805b40bb805400a6051804e018a01aa05fc08e8178⟩, ⟨0x1a9a11485001800ac0438200070029,21,0x9001d8012c03d80e002f601fc0220073022c01c40b6016d02ee014c04d805402fe02700a80152⟩, ⟨0xd856a684c825c0e404a02020f1068030010e07902c80e0052019,11,0x6809780c401da03bc05b00a1007e029805d0000⟩, ⟨0xdebec2b53422c11484041e20ea070821c0b2029,47,0x414084809001260350067819100e4021c022004300920108027810b031a063002001680076063c08d8135024a05600900128024e049808300d8030605b00b681770276014c04d805402fe02700ac8190028c062808e80d5⟩, ⟨0x6f5f615a9a11484041e20ea070821c0b2029,53,0x109012003cc049810201a802d0067803e032200ec02300b6017e043c07d814e032402e80940127024c04ec04d81590318037802180720088022404380450084042c0c681190320015006c0106030604800b6016d00a605180c500d502fe027008e8177⟩, ⟨0x37afa9a11484041e20ea070821c0b2029,56,0x34032408800ca01ee01f403d80ec021201fc04800810126028406a006c014c034c06801720326021c0448072008a011002180f000840378085818d023206400900128024e041800000d8030605b00b681770276014c04d8054028c05fc04e011d01aa06280a78152⟩, ⟨0xd4d690013208702080fc07a028,12,0x2f60134022809101100420083817e00c605b00b68177⟩, ⟨0xd4d06d82800f606002c813208704000fc05201f,10,0x8180ec01ca024003f804b009805dc04e009b⟩, ⟨0xdb03d817c0b705a82c8132096,2,0x848105⟩, ⟨0xdebea682020f1075038410e059,59,0x3fc0810005012402440cb803b017802fc092010f01f401c8043808901bc03900220049009405ec0cb011b024404d409a012e025804c40b00157032802e80940127020c03ac000016c02da05dc09c009b013205e00ca805300a805180bf80d50314027008e818302fa05bc0b88129⟩, ⟨0x1bd7d4d08a02020f1070821c0b2037,57,0x3b032202f00ad00bf0248054c07d007200fc033c06f00e40088010c03f80d4009405ec04480920100024c026817c017404800940127024c0418075816c02da05dc09d809b013206540298054028c05fc06a818a013804740c1817d02de05c4094812b025a04cc08b8198⟩, ⟨0x1a9a11405002500fe07c03ac1c20d806002dc16a0990438200070029,40,0xa40338064807f001005a8076005f022404100748123021e01c807d004400860378021010a020203cc0848106000003600b6016d02ee014c04d805402fe02700bc012d029a055c0b200e5⟩, ⟨0xdebea68450101078838410e059,44,0xd2030806880ce0046004c07400510114005408d0088033402400cc815702a802e80940126000005b00b681770276026c0bc019500a601500a3017f01aa062804e011d030605f40b78171025203180660198⟩, ⟨0x6f5f58c101078838410e059,53,0xc800d6031006180230026044402c800c010e01c00558045005e0110079004201bc042c0c681190320058c0a8819b022e04c80cc0178032a02640298054028c04ec09000d502fa05bc0b88129020c062800000d8030605fc04e011d02d805b40bb816e⟩, ⟨0x358c2290a004041e20e10438164068029,55,0xfc01d00b6029403b807c001d01d403b008480a100fe02400530081012601c806900440086010806f010b031a063008c809b0320014c02a00ba02400354083018a01b0060c000800002fe027008e816c02da04a80c0819c024c049c09401590112021c0bb816e⟩, ⟨0x1ac60e404a02020f1070827c10e05901f80f4068029,46,0x7c014a004203b001d010902cc03a803f8090007602840408093032202980690072008e011005d0120020c062806c009c023a04a80c0819c024c049c0940089010e05e004d80e403060378021010b02d805b40bb816e⟩, ⟨0x6c2b53426412e0720250101078834018008703c8164070029,11,0x3b405b0112016e059405f003b0142064405300ba⟩, ⟨0x1ac610886b82020f107083601aa0be05a82a813e0990438134030008,34,0x3f807e005204cc00f0125015804000578124021c03e40af814e0294052c01b0102020c03600bf80830138047407200de00120108085816c02da05dc0b70000⟩, ⟨0xd8508541a80cc01e008003a005,5,0x24001e004805a0009⟩, ⟨0x6b18452101078838413e08702c80fc068029,51,0x2780500004007e00f40d001a100f002ac07800f2033c010806f010b0174041806c018302fe05b00b68152010e05dc0bc01430288050400a00720000046408c019f027205080ce808902b206040930127025004a80ce016e03140474090009b⟩, ⟨0x358c22908083c41c208702c80fc068029,24,0x31a068808300d80306027008c8118033e04e40a1019d011205640c08126024e04a0095019c02dc062808e8120⟩, ⟨0x6a6845822108083c41c20d805c02b414809d04c825810e034,13,0x132024a037c04300d70218048008300d8010e05dc08c8155⟩, ⟨0x1ac611484041e20e10438164068029,62,0xf0029015801e80c3812501560218079007601bc04280d20155029c052c07a01670222041c037018203460630005011900280460039019f0272050c0a1019d02f002e809000d5020c062800000d8030605fc041809c023a05b00b6812a030206700930127025005640a9015d0112021c0bb816e⟩, ⟨0xd6308a42020f1070821c0b2034,14,0x83818000c60694043818302d805b40bb816e026c06700940127⟩, ⟨0x6c2b3cc1e00ea07481c20d006002d413e099040016408203801a8080010005,25,0xfd0242040808780b4017a027405d809e004800080a2014200a6003802280090084042c05d01060182005c0b4008f⟩, ⟨0x358c2a011488441e20eb07082a413a087010007c018008,17,0xaa014402cc0508115003e047c03d011e026404800b6817702dc05480ae0163⟩, ⟨0x3615a9a11088243a81c807983841a00cd05a827813208703c816406a029,20,0x13c02800058010014602d403880b401ea03f805d00d901c6000006c0101021405b00b68177⟩, ⟨0x1b0ad6308843a81c80a083cc1c20d005a827813208703c816406a029,20,0x200043405a0007015606a405d001702d0023c0000178020204280b6016d02ee05b80a10141⟩, ⟨0x358c2290a084041e20e105a82a410e059,58,0x37800a004a01b40d4011f022e04c809281aa02860604093015902a2058c06280cb02d6033409b0128024e031c0a5814e02ec042802501a702c405840af0037020c02e80208168011e05e00308107034c04a80ce009c02fe00000c50183023a035409000eb02d805b40bb816e⟩, ⟨0x1ac611484041e20e105a82a410e059,41,0x18d032001500d581a702c405840af0178006e018408380ba02400354083018a000003600bf809c023a05b00b6817702dc04a8020816803060314065816b011e069806681360250049c063819c⟩, ⟨0xd6308a42020f107082d410e059,30,0x61006a00d2008803a007202f005a403001120358005c0b4008f01aa0628000017f013805b808e80c7019a04d80c0819c024c049c09401a6⟩, ⟨0x372407903901a80d2029,3,0x3080350069⟩, ⟨0x19e606002a010007203501a008203801a80a4048020,8,0x11405cc0a1808b027400880118178⟩, ⟨0x37adb0ad4d099039010107f03f01e20d0060021c0f205901e80e006a029,13,0x143027402280cf80d200e4022c03a00d5013805b00b68177⟩, ⟨0xd4d08a426813209403401680b0056828011008703c819c07803801a80b4052027,14,0x7b00f000840380007007f0058017000c816c02da05dc00a8000⟩, ⟨0x6f5b615a9a11484041fc0fc07883401800b4050022010e07902c80e006a029,35,0x178042005600ce023406101b1023001c800c019f027c04f40a481390284014c0d80113035e06b800a80d5000005fc041809c02d805b40bb80c7019a04d80ac811c⟩, ⟨0x83440a0b404001e40e406a034019407803801b80d405a005,11,0x5d003a809500b00258008808d005c052409f0016⟩, ⟨0x1a9a09b034015a0a9050026412c08703c81d40ce05901f00dc06a015,15,0x1fc06d805d01ec01680a60042006000c4007000002d805b40bb8094⟩, ⟨0xd6308a42900f107082b414008804381e40d006701b80b4050027,20,0x15a018808500ab00ee03d806e00f001c001fc02e805f0240053c031806402d805b40bb816e⟩, ⟨0x19e6132096045221810a881422c0e105682a414009c04382000fe07c03b01a00ce05902a00f005a026010006002e014,21,0x79010402c4064805b02f400d005400dc0038009006f004e0084042800080c002900028000003b⟩, ⟨0x6b18452101078838415a087034016407802d,70,0x13007f01c0009c078017b01ec01200db0033006406d40da009301a402380460096012803080d98000018e033408e0065012204200c0013600c605f40b78171025205100a00145028e052409b813f028404f00a18053013803540bf818c00c806c80d681a603020498095019c01b0062808e8127025005b00b6817702dc04180c18120⟩, ⟨0x358c22908083c41c20ad043816407802d,42,0x7b00f0008403840070114005a028405c80a5036e02e80ac806300c806c80d68181024c04a80ce00d8020c060c0938128024005b00b68177027c0508029809c031403540bf816e023a005800001a6⟩, ⟨0xd856a684c825c12c07201e20c0054821c0f2059,8,0x16c00fc076803b0142059405300ba⟩, ⟨0x6b18452101078838410e059,29,0x740370046003901b900c601940d9011c035a06980ac8120020c062806c0183013804740b6016d02ee05b80950181033804980938128⟩, ⟨0xdeb6c2b58c2050e406602680fe07e03c41920b4054828013208704001e40b204101c00dc06a02d,25,0x9a016002c404980c201a400b801580b8006202d804f80e701da045408a00a70174036006380cd026c01d000b0000⟩, ⟨0x6c2b3cc21510886602680b4050026410e079030016409203c01c00d405a020,20,0x4801080540057001a00ac01c003101cc02d801d80a4007a028c05d00d8001400580000148⟩, ⟨0xdeb6c2b58c2050e4066026813207f03f01e20c905a02a414009904382000f205902080e006a02d,9,0x310058039c0dd8114017401d000b0000⟩, ⟨0xcf308c43300d005682a4140099043816406a015,6,0x7e00dd008400c40070000⟩, ⟨0x19e6118834015a0a9050026412e087,5,0xf10214037407200d8⟩, ⟨0x353423111184b81a00ad054828013a09904381fc0ce037,6,0x13007f0054036c07e00f6⟩]
def os : List (Nat × Nat) := [(391,0x36141ce07583841b00d005c02d41600ad04c825810e04e), (392,0xdebec284c825812408a41e20ad050022010e04f0178080010005), (393,0x6f5f61426412c09204520f107583841b00b805b82d415a0990438080010005), (394,0x10107883840b2039), (395,0xd4d69004901b608083d81c20d806002e016409904b021c07e03d), (396,0x19e611483401600ad050026412e087), (397,0x6a684520d005802b414009e044021c08203f), (398,0x353424811486d82020f307883841b00ad04c821c07e03d), (399,0xdebea684902290db04041e60f1070821c0b2029), (400,0x1a9a11485001800ac0438200070029), (401,0xd856a684c825c0e404a02020f1068030010e07902c80e0052019), (402,0xdebec2b53422c11484041e20ea070821c0b2029), (403,0x6f5f615a9a11484041e20ea070821c0b2029), (404,0x37afa9a11484041e20ea070821c0b2029), (405,0xd4d690013208702080fc07a028), (406,0xd4d06d82800f606002c813208704000fc05201f), (407,0xdb03d817c0b705a82c8132096), (408,0xdebea682020f1075038410e059), (409,0x1bd7d4d08a02020f1070821c0b2037), (410,0x1a9a11405002500fe07c03ac1c20d806002dc16a0990438200070029), (411,0xdebea68450101078838410e059), (412,0x6f5f58c101078838410e059), (413,0x358c2290a004041e20e10438164068029), (414,0x1ac60e404a02020f1070827c10e05901f80f4068029), (415,0x6c2b53426412e0720250101078834018008703c8164070029), (416,0x1ac610886b82020f107083601aa0be05a82a813e0990438134030008), (417,0xd8508541a80cc01e008003a005), (418,0x6b18452101078838413e08702c80fc068029), (419,0x358c22908083c41c208702c80fc068029), (420,0x6a6845822108083c41c20d805c02b414809d04c825810e034), (421,0x1ac611484041e20e10438164068029), (422,0xd6308a42020f1070821c0b2034), (423,0x6c2b3cc1e00ea07481c20d006002d413e099040016408203801a8080010005), (424,0x358c2a011488441e20eb07082a413a087010007c018008), (425,0x3615a9a11088243a81c807983841a00cd05a827813208703c816406a029), (426,0x1b0ad6308843a81c80a083cc1c20d005a827813208703c816406a029), (427,0x358c2290a084041e20e105a82a410e059), (428,0x1ac611484041e20e105a82a410e059), (429,0xd6308a42020f107082d410e059), (430,0x372407903901a80d2029), (431,0x19e606002a010007203501a008203801a80a4048020), (432,0x37adb0ad4d099039010107f03f01e20d0060021c0f205901e80e006a029), (433,0xd4d08a426813209403401680b0056828011008703c819c07803801a80b4052027), (434,0x6f5b615a9a11484041fc0fc07883401800b4050022010e07902c80e006a029), (435,0x83440a0b404001e40e406a034019407803801b80d405a005), (436,0x1a9a09b034015a0a9050026412c08703c81d40ce05901f00dc06a015), (437,0xd6308a42900f107082b414008804381e40d006701b80b4050027), (438,0x19e6132096045221810a881422c0e105682a414009c04382000fe07c03b01a00ce05902a00f005a026010006002e014), (439,0x6b18452101078838415a087034016407802d), (440,0x358c22908083c41c20ad043816407802d), (441,0xd856a684c825c12c07201e20c0054821c0f2059), (442,0x6b18452101078838410e059), (443,0xdeb6c2b58c2050e406602680fe07e03c41920b4054828013208704001e40b204101c00dc06a02d), (444,0x6c2b3cc21510886602680b4050026410e079030016409203c01c00d405a020), (445,0xdeb6c2b58c2050e4066026813207f03f01e20c905a02a414009904382000f205902080e006a02d), (446,0xcf308c43300d005682a4140099043816406a015), (447,0x19e6118834015a0a9050026412e087), (448,0x353423111184b81a00ad054828013a09904381fc0ce037)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 391 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1268496122846c0fa43d00f243be0e9038b0d6c3430cd831e0c382fe0bd82d30b282c80b042ab0a4c29009e426609381f3058814c04ec10f03f80f5028008801ec067018c05f016c0580158055014804f0128049011c046010003f00f403600d002d00a80290094024007c0160048010 else (if page<2 then 0x21948532140846211083c20b480d203080b200c7bd1ebc7ac1ea479e1e3c7641d747541d347481d106e41b8c6db1ab86ac1aa46a41a2068719a0660196c64718fc63c18c8609180c60015ec56b159c556150053c14e4538149c5231478511142850513b84ed13984e113544d012f44ac else 0x398ce0e37dcdd23608d7735b8d4f3538d4b34dcd353438cea32b8ca8327cc7e3120c2a30a4c0d2f8cbc72eb4b8c2e20b812dfcb6e2db0b5f2d6cb392cc4aad28dca2328809af2690989257895c2558955252894924ec92d24a89242480914244090f243890a23888a6225887a21c086b)) else (if page<5 then (if page<4 then 0x48c122f48851e447791dd47691d646f91b74629148450d14144d112f446d11244190fc43c10e0435d0d6433d0c943210c643010be42f10ba42e10b642d50b1428909f4271096420107b40d502c4091021407d00a3fe0ff33f94fe23f5cfd63ed8f9c3c20f033bbceee39e8e69399ce65 else 0x5961651592d64558d163158c1621585d60d58015ff57ad5ea579d5e557895d157315c557055b156c15af56b95ad56ad59d562557b55e557055a954a5371466517d45a508d422507941b50354024f993df4e693814c953234c1d2fc4bd12e94b212c14b012b349b9268499523e48ed231) else (if page<6 then 0x65f597064e592e633d8c9631989b61f5845611183f60c57f65fbd7ee5fb57ec5fa17e65f617d55f517d35f457d05f3d7c05ed579f5e0d7815dfd77d5dd576f5db57645d8d73f5cf973b5cd97325cb572c5c997205c6970b5c297095c217075bc16b95a1167559d167359c967159c166f else 0x1b9d6e6db9a6e21b706d99b65))) else 0; (w >>> (14*(i%64))) &&& 16383
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6140 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6140 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6140 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6140 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6140 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 51, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6140 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 371) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.u60Bank74255) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg371 : ∀ k : Fin 13, 6176 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 6576 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (371+k.val)-6176) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 384) : 6176 ≤ seedRef (i) ∧ seedRef (i) < 6576 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6176) := by
  have h := origin2Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6176 ≤ i) (hi : i < 6576) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6176) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6176+(i-6176)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6176) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg384 : ∀ k : Fin 7, 6993 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 7070 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (384+k.val)-6993) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 391) : 6993 ≤ seedRef (i) ∧ seedRef (i) < 7070 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-6993) := by
  have h := origin9Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6993 ≤ i) (hi : i < 7070) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-6993) := by
  simpa only [show 6993+(i-6993)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-6993) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7070, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs371 : i < 371
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs384 : i < 384
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<58) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<58) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State10]
  by_cases h : i<7070
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7070 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7070) hj
    change Sat f (wantedMask (i-7070))
    rw [q]
    exact outGood f good _ hj
