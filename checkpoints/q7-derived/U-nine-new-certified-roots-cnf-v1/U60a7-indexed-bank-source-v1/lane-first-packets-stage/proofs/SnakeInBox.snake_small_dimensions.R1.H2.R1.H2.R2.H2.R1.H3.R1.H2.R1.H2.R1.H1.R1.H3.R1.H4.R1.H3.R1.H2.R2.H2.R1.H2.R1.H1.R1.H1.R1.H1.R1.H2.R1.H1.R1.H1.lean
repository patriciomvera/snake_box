import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0x5401a006, 0x7401a006, 0x9401a006, 0xb401a006, 0x13401a006, 0xe806402a006, 0x1a806402a006, 0x2a806402a006, 0x9402a006, 0x11402a006, 0x13405a01d007803801a80b4032006, 0x1680a404a006, 0x1a80a404a006, 0x3280a404a006, 0x1a80b404a006, 0x3280b404a006, 0x3280d404a006, 0x32813408a006, 0x32815408a006, 0x10e007, 0x6f5c0a00300100038018008, 0xdeb813c09a030010007c018008, 0x6f5c0e204f0178080018008, 0xdebe84811e0870280080018008, 0xcc6046013005801c0080028008, 0xdeb897009e04d016808003e008, 0x32009, 0x41807c030015009803c010007402800c, 0x6f5c0b803c010007402800c, 0x4b015806c01680a804800c, 0x12c07883b419a03c01800b404800c, 0x12c05e82d413a06c01800b404800c, 0x4b015806c01e00b404800c, 0x9602b00fa06501a80c005a00c, 0x11a00d, 0x13c03e00f, 0x13c05e00f, 0x4600b0038010006402c014, 0x460130038010006402c014, 0x1a3e08c02d816805802b8080032014, 0xcc6092023007903080d4032014, 0x6f5c0fa04d016808003a014, 0x663023009802b80e0040014, 0x13405a01f40f203801a80b4048014, 0x1c806402e015, 0x4c806402e015, 0x4c80e4032015, 0x4c8164032015, 0x12a015, 0x8540bc03e017808003e016, 0x5580ec05e02c015c08c016, 0x1b807c032017, 0x12e017, 0x37ae05c01a80b403a019, 0x6798042019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x1c80dc052019, 0x4a015006803380dc052019, 0x3c80e4052019, 0x68f82500b405401a005a019, 0x5e0100079034015406a019, 0x4c8164072019, 0x348017805b02d010007903b01a00b0019, 0x3c81840b2019, 0x5c826412a019, 0x6c826412a019, 0x5c826412e019, 0x6c82e4132019, 0x920132019, 0x679803c01c, 0x27807c02000f406801c, 0x679813801c, 0x9602b00fa06501800b404801d, 0x1e80d405a01d, 0x3e80f405a01d, 0x13a01d, 0xcf3028813c01e, 0x3f80fc05e01f, 0x2f815c09e01f, 0x6bd42c00e003881700b0020, 0x4a00d003801800a404c024, 0x4a015006801800a404c024, 0x2500a803400dc052024, 0x2500a803400e0052024, 0x4b015807102680f005a024, 0x6f5c0e806c0340194088024, 0x5480e4052025, 0x14a025, 0x3380bc052027, 0x3380dc052027, 0x19c08e027, 0x1dc0ce027, 0x14e027, 0x19e607c826410e028, 0xcf302e010e028, 0x6a01d00a90530290110028, 0x6798150028, 0x6798162028, 0x4b2028, 0xc405a029, 0x960062029, 0x1b670f803e41e40f10760340152029, 0x960152029, 0x4a805c02b, 0x8841d80ae056829011802c, 0x6b01e20cd05e02b414802c, 0x684815802c, 0x684816202c, 0x4ba02c, 0x97006202d, 0x3e80f406a02d, 0x67982500a8051019c07002d, 0x36819409a02d, 0x3e81b409a02d, 0x3e81b40ca02d, 0x5682ac14a02d, 0x7682b415602d, 0x97015a02d, 0xd1f06b81540a904f821c06c02e, 0xa804c8258124033009c02e, 0xd0908b01dc0ac054823810e02e, 0x6b81dc0af055029811c02e, 0x66417c0af056029811c02e, 0x8b017c0af056029811c02e, 0x68483c20be056029811c02e, 0x6b81dc0be057829811c02e, 0x684815c02e, 0x6202f, 0xa8415e02f, 0x25c0bc01fc0f205f02c0150070034, 0x2e807c03c01d40a8034, 0xda03d01780b805a8290128034, 0x68f8168034, 0x4ca034, 0xbc02000f20760388194070035, 0x99016a035, 0x68f816c036, 0x3c81dc0ce037, 0x3f81e40ee037, 0x5e010007903b01d00d0038, 0x172039, 0x1f40ea03d, 0x17a03d, 0xc80600218090040, 0x35ea0e10640284090040, 0x1a3f0640300090040, 0x1a9c0640300090040, 0x26412e09200c0040, 0x6a68180040, 0x28806402a0130090045, 0x36817409a045, 0x3a81740aa045, 0x18a045, 0x4001d80e106e036019c0cd05002300c004c, 0x11683b01c80d006683201600ad050022010e04c, 0x1a9072834019a0ad054828010e04c, 0x3b01b80d006683101600a0047023011004c, 0xe603701a00cd065031011804c, 0xe603b01a00cd065031011804c, 0x11083b01a00ce066831011804c, 0xe603b01b80d0066832811804c, 0x8b41d80dc067033418804c, 0x6a7419804c, 0x14409e04d, 0x92419a04d, 0x1a9d077839c0e004e, 0xe703b81ce0d0067832810e04e, 0xd4e87381fe0f106b834010e04e, 0xe703fc1a00cf065031811c04e, 0xe703b81bc0d0067832811c04e, 0x6a7419c04e, 0x1c40a204f, 0x92419e04f, 0x6b241a8054, 0x6b241ac056, 0x1b2059, 0x1ba05d, 0x100070836019a0b004e8238110060, 0x33cc22d08003f41c20d806b8340124060, 0xcf307802000e106b83541a0060, 0x6bd41c0060, 0x6f5c4620e0068028011c061, 0x6bd40cc064, 0x6bd41c8064, 0x1ca065, 0x6bd41cc065, 0x6bd41cc066, 0x1da06d, 0x2000f1074038419a0ad0500238110070, 0x4001e20ec07403401700a90530290110070, 0xf804001e20e506802b4152070, 0xdb387c02000fd0728340152070, 0x1b670f804001e40e806682c015a070, 0xd7a87c02000f10740334160070, 0x6d9c162070, 0x2000f907a03c41d80e806c0340170070, 0x542070, 0xd7a83e0102071, 0x7883a4162071, 0xa801e2071, 0x1b6707e03c80f8072, 0x35ea073, 0x1ea075, 0x6d9c1f0078, 0x6bd40fc07c, 0x87418c0a604b0238110087, 0x88818c0a604b0238110087, 0x8b41ce0cf0530258110087, 0x264112087, 0x2a4112087, 0x970112087, 0xf883401600ad04f026411c087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x33c11e087, 0x126087, 0x4f826412e087, 0xf8834019a0b0050026412e087, 0x5b826412e087, 0x7b03c41d00e706782dc132087, 0x146087, 0x6a01d00b805782a4148087, 0x5782a414e087, 0x5b82a414e087, 0x5b82bc14e087, 0x31c14e087, 0x12c02e0152087, 0x6b833c18e087, 0x1b80d005e02c014009d04a0238118088, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x88c1a00b00500238118088, 0x8b41a00b00500238118088, 0x118834015a0a9050027411c088, 0x114834019a0ad054828011c088, 0xcc03e41aa0b5050026412c088, 0xd403a01700b00548298148088, 0x9603500e80548298148088, 0x8701b80bc050027412808c, 0x8c41b80bc050027412808c, 0x11e08d, 0x2b413a08d, 0x2f413a08d, 0x33413a08d, 0x37413a08d, 0x33415a08d, 0x9903681b207f83d01780b905a8290132092, 0x7501e80dc06c0354188094, 0x8b41e80f206e0354188094, 0x5a8274132095, 0x6a8274132095, 0x4500fe07c03981bc0d806b831816c096, 0x492098, 0x12c07801fe0f9078838413e099, 0x5c82d4152099, 0x5c82dc152099, 0x7c82e4152099, 0x7e02000f90728354152099, 0x7083641aa099, 0x679813c09c, 0x3b80fc06e835019809c, 0x13e09d, 0x5e82d415a09d, 0x7e82f416a09d, 0x6e835419a09d, 0x70837419a09d, 0x7083741aa09d, 0x7e83741aa09d, 0x5f82dc15e09f, 0x6f835c19e09f, 0x12e87802000e106e03601a00a0, 0x4b822008003c41d80e507083701b00a0, 0x679b31a0a2, 0x8881e80ec07403941880a4, 0x8c01e80ec07403941880a4, 0x7282b41520a5, 0x7282d41520a5, 0x124039416a0a5, 0x3b41ca0a5, 0x4b20a8, 0x3c41620a9, 0x5c82dc16a0a9, 0x7c82e416a0a9, 0x6bd45401f008003c419a0a9, 0xd7a83c41d20a9, 0x6a81580ab, 0x3d80fc07683901980ac, 0x4ba0ac, 0x3c41620ad, 0x7883b419a0ad, 0x7883b41ca0ad, 0x1620af, 0x7883bc19e0af, 0x7883bc1ce0af, 0x7f83c41de0af, 0xf804001e20ee07603a01a00b0, 0xdb389201e20b1, 0x4ca0b4, 0xd7a87e02000f907403601700b5, 0x7e83d41aa0b5, 0x7c83d41ca0b5, 0x7c83dc1ce0b7, 0x7e02000f907a03a01ae0b8, 0x7e02000f907b03d01d00b8, 0x8702000fd07a03b01b80bc, 0x8b02000fd07a03b01b80bc, 0x3f41da0bd, 0x26412e09201c00c0, 0x72835419a0c5, 0x3b41ca0c5, 0x77833c1960c7, 0x7281980cb, 0x72819c0cb, 0x3c41a20cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7883b41ca0cd, 0x7e83c41da0cd, 0x3c41a20cf, 0x7f83841be0cf, 0x7883bc1ce0cf, 0x7f83c41de0cf, 0x7c83d41ca0d5, 0x7e83d41ca0d5, 0x3f41da0dd, 0x6bd41cc0e4, 0x3b41d20e5, 0x7e83c41da0e5, 0x3d41da0e5, 0xd7a83e41e20e9, 0xdb383f81f80f2, 0x35ea0f3, 0x6bd41fc0fc, 0x37ae119, 0x37ae129, 0x42212b, 0x37ae12d, 0x37ae135, 0x41813d, 0x42013d, 0x42813d, 0x41a145, 0x37ae14d, 0x37ae157, 0x37ae161, 0x41a175, 0x37ae179, 0x4441a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x43a1af, 0x4421b3, 0x4581b3, 0x4421b5, 0x4581b5, 0x43a1cb, 0x4421cb, 0x45a1cb, 0x4421cd, 0x4601cd, 0x43a1cf, 0x45a1cf, 0x4421d5, 0x4421dd, 0x45a1e1, 0x4421ed, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4501f9, 0x9744b2249, 0xa844ba249, 0x4ca249, 0xa804b8258, 0x542259, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x37adbc1, 0x1a41, 0x24808c02600f20400148094032006, 0xdebe8fb3cc1cc07e834019a0bd0568130052006, 0x6f5c0aa04d0120050010006, 0x353a0f80788344040019, 0x2000f407883b01d00e50680310148070, 0x6a7742408f043818403200c, 0x53019806c030815409a006, 0x6f5f6cfa3e124021c0c204d01680a0032014, 0xd4ee8f81e20c8060021c0d2040, 0x353ba3e08003c41a20c004c021c0d0019, 0x2a108003c41900c004c0120080019, 0x6b242000ec066831014008c03c8164098019, 0x6bd758f98c12e07e02000e807003001520980148080032014, 0xd6488841d80e805a82b409a02400a0030010006, 0x2000f10668320180098024010005a019, 0x3e01000788320180098024010005a019, 0xd7ae8f84b01a8074039c15a0a9043813405a019, 0x1bd7cf30a804b024806602b809a03000c8054018006]
def ts : List Step := [⟨0x6b2747c2a011888b43b810007883401980c804c021c09a04802000b4050019,46,0x8380ec016802d40888092016002c405b002b003206380cc00810100038406b80f0022c05200cb8122023e034c047017c00c4018003200da0226037c0c18150030a06100c1001b006e05f80bf80ff000800500b8015f⟩, ⟨0x347c128054829c10e06801800a4048019,5,0x3a01140148071005e⟩, ⟨0xd1f09203500e807282c01520a604400e4052019,5,0x118010c03bc01c808e⟩, ⟨0x1a9dd1f088835c1aa0d403a01600a904c021c0d004d01680a4032014,53,0x114028c01d403b0120019401e0015004e008e005805600e601a0036004000b0006a016802d802b004e01480cd80b80172004804d00af0000062408980df029c060c0658150003600dc0bf017f01fe0010069819a001800500328151030a06100c10181⟩, ⟨0x1af5d1f09203500e807282d41600a90530220052027,7,0x22808e005b01de02e008c00ba⟩, ⟨0xd4e87381ce0d0065021c0e004e,3,0x2a005380ac⟩, ⟨0x6a7747c2220e706b83541a807883401940a904c021c0e006802680b4052019,30,0x29019d033605200cf0016008e021800300070338066808f80d302a206140c2001b006e05f80bf812b01fe060c0c10181000801940060014⟩, ⟨0x1ac9cf30a804c825812408843f010007883941980b502680e40520270120064018006,30,0x198050008e01e4058002d000c016802e005d0262065005c012f024a02e80ad01850308006c091017c016204b4047014c019a00f00c18182⟩, ⟨0x1000788320180098024010005a019,60,0x19804c802b801200e404c005c814803400530066808a00780238043805400a6015401c003d0234067c0060065033204e80bc015f02c405b00b7816802c005d00ba817702ec05c80b9819601480654002001402fc05fc0c18151030a06100c1018101fe06400c780940122024c0648191⟩, ⟨0x12e09201a00c806002c015a048020006402a00c,25,0xe7021a02480c600f4021204d804a8049015e021804380060010001c018801402fc05fc04981820302025006a0091⟩, ⟨0x1ac9d1f66304b824808003c41a00ad05481c009a0400120064028006,27,0xa404a80cd010c04b00a28194022805d00b98125022c030005c8012013402bc0000189030605400c281840036047c0c10005⟩, ⟨0x10007883201800980268120080019,45,0xc5016204bc08e81250032033404300b900b0061c006800e0346068800280140226037c0a801850308006c01b817e025603fc0c18190031e0244064806c02fe024c032011f023405f003701a1032206080c08094⟩, ⟨0x35ea22d11084001e20e106803341900b005682a410e070026012008002c,11,0x1a808b00d8013802f804900d400dc047c09200f8⟩, ⟨0x8003c41900c004c0120080019,39,0x1c0438193026c06940bc017502ec05cc08f00a40348047c08d006402f801b003701a1019206440c8012b01fe060004b00140226037c0c181820302063c04a0091006e05f80bf8093⟩, ⟨0x3c41b80cd05a82b414009d04a022010e04c,13,0xa2027605ac0b380d901e403c407381090248048c09e00f6⟩, ⟨0x6a77424100076028013208f0438130032015,17,0x9b020a02d80c600d90304000407b010b009200180bf00af001000500c080a4⟩, ⟨0x6a77424100076034016a0b0050026410e04c01800b4032015,30,0x3a00b9019404dc0850020013c039c0d4014e0306032c0a981850308060806900310012000407b010b009200180bf00af001000500c080a4⟩, ⟨0x35ea0f107683340d004401800b404800c,14,0x478057019402e400f8140027e02f40a701830196054c0c28184⟩, ⟨0x6a7747c10007882801320870340130032015,32,0xaa018c08d81a9035401bc0360122034e042c02480af010c00180178008000e0004004800a006200500bf017f02a206140c201820302034809e00a4⟩, ⟨0x353ba3e07882c415809904381a003200c,33,0x13001bc02f0066808a00b402b001e005400a6005c02a800c0190020003180c40236049800a018302a206140c201820302006c01b817e00de0488036017f⟩, ⟨0x7c83c41d00e706782dc132087,2,0x6f0130⟩, ⟨0x6bd742410007c83c41d80d006782dc1600ac04c821c052027,15,0x1ec090016202c005c80b9812a024e020002d00bc035a036402f014c⟩, ⟨0x6a7747c10007883b01880ac054026410e068026009003200c,48,0x29e04f808000510164028c03f007d021e01380120080002a006000b80ad015806b8066803c007e0318045005e00aa05f002a005300c4046806f818302a2056c0c281840304060400d803702fc04f0052006f024401b00bf81ac⟩, ⟨0x35eb9e60f883b01a00ce066831014004c016808002800c,20,0x16e02d809f00ca0098007402480b201ec03cc05180a102ee05d80b9814e0306032c0c28184⟩, ⟨0xd4ee8f82000f107603381580a004c821c0d004c024009003200c,58,0xe01580082025c020004b007c022c01600bb0178011c0450086019a031c094002402040404047005f010000540728068002e02b40be80c3023c04a80d800ac030605500ae803702fc04f0052006f024401b00bf81ac023e06bc04d0000035606140c20014003606080c08186⟩, ⟨0x3593a3e08003e01e20ec06683101580a9050026410e0680140090032014,43,0x4480b700b601f402e4020813d0198022002000af011a023006700ca007c031c045002c010c03180210102008a0404047017c00c001900bf014e019605500ae818503080488036017f019a060c0c10186⟩, ⟨0x6b2747c10007c03c41d80cf06683101600ac05482801320870340090032014,36,0xf0016c02d0106017803d809000d101d605880b000dc02ec05c80b9811e00a405f401e019a00d006c8066817e030605440c281840304034809e006f024401b00bf80d9⟩, ⟨0x6a7747c10007883b01580a004c821c0d004c024009003200c,53,0xb013200e40258036010c02bc02481170208052007b00bf02f0034407580c901b805d40bb017d00ce0668034010300be06cc06c81b1023e06bc04d0000002805f80a7018302a205500c281840304060400d80d2027802900d5806f024401b00bf81ac⟩, ⟨0x353ba3e08003c41d80ac050026410e068026012003200c,11,0x404043006200c0003c00601b400d800500bf017f⟩, ⟨0x6bd44b00ec074034019a0b005682a4140088043813006a025,12,0xd403a407080d701e0027405c800f0022016400a00f8⟩, ⟨0x6a7747c10007883b015a0a9050026410e04c014006402800c,54,0xa180fe015204a808800e6015c05d80b600a101d603a007480ed01ac01380580034005000980c9009a000006d80450086019a011008100450202023802f806000c8037c00a018302a006140c2001b006e05f80bf804601a404f009180f80148047c0c10181⟩, ⟨0x1a9dd1f04001e20ec06402b41520a004c821c098048020006402800c,22,0xc600b601d606940bb017300ee0478064817902fa01a00db817f0304060402300d20278048c07c00a4⟩, ⟨0x6a7747c10007883b015a0a8050026411e087034013003200c,29,0x3d034e01b8021817c0136031808600ad016c041805600180318035806c8151030a06100c10181003600dc0bf017f01a403e0052011a⟩, ⟨0x1af512487c02000f106682b415006801680a4032006,15,0x53006680c20078032402a817a001801dc0a7018302a206140c20123⟩, ⟨0x1af5d1f088443a1f008003c41d80cd05802a013208e046021c0d004c012006402800c,30,0x9501390298033c06680dd0140028401e008a00bc026802a805400a6000000a018302a206140c2001b01a404f0033011a00c405f80bf816a⟩, ⟨0x6a7747c10007883b01900a004c821c0d004c024010003200c,51,0x1fc0718129021e02280a68106007606200848082010c02e0035806a001a003802c81bb02f801b80dd017602c405a80b080eb01d003a40dc8062023406e007c0123036a00500bf017f029c060c0a88185030806080c0804601a404f005201ab⟩, ⟨0xd7ae8f81e20cd0540280132087034013003200d,28,0xa2043005901a701f8021801c803f018c01540be0062023405440ad8185030800dc069000300dc01b00020049000400500bf017f⟩, ⟨0x7c41d80d006683201600ad054828013c099046021c09802c,8,0xd4045806c009c01aa05d80b980d2⟩, ⟨0x353ba3e08003c41d80c8050026410e0680260120080019,51,0x36404d80b3016c01040858026015e00d001f008a010c031c0668102008a0404047005f01ca01a00be80c3023c06f808f81bd0210011c024806c00da00080020023037800500c1815002ba06140c20182030200dc0bf017f01a404f005201ab⟩, ⟨0x1a9dd1f04001e20c8050026410e0680260120080019,50,0x9d809f01b205ac0b380e701e403c408580fc01ec02bc04300490120004c04d0022035801280108000000801bc008006c0244032805c8124028004fc05e81bf035604f0052001402fc05fc0a701830196054c0c281840304060400d80d2⟩, ⟨0x1b67cf307b039c1a809603c81da0d006783301940bd05a82b013a088043813805a00c,16,0x1c8018403101490154003002c8121029a008009a801400de048805e80d9⟩, ⟨0xdb3e7984c812c07903b41a00cf06602d41600ac050027413208c043813805a00c,24,0x10a03e40a58119024205340a380e7038203f004480da02c605940b8815e01d405b0074013a02d003a406c80d2⟩, ⟨0x1af507883b415804d01a80b4032006,18,0xa500ca017201c000900210000003c003814e0306032c0a981850308006c00280bd⟩, ⟨0x9904580ff07a02f016a0a404c8250124034,4,0x10a03e40b30164⟩, ⟨0x359226407883b41ca0dc06783301780b504c825012408e0270134068006,24,0x16c05080c680ab015e04e807d816d02d207100a2014d0270052c0a50119029c060c0ac81850308060805e8141⟩, ⟨0xd4ee7981e20ed05a82c01580a004e826410e068026810005a019,54,0x19004f010601a4042015202b8055c0ab015500900338047802e005e00c00040057000000780108012002002e40e280f501ee070807e00d9028202b000d0047009a03680a7018302a605740c28184003600dc0bd8005014c011809100bd038606080c08014⟩, ⟨0xd4ee8f81e20ed05602801320870340134080019,27,0x9001001720528065002a000c01240e30086038605380c180cb030a06100c10181003600dc0bf006c02fe06b00028014⟩, ⟨0x1a9dcf304001e20ec0720330158087034013405a019,40,0x27402a00a1814102ce05b00560133021c00680650047009202bc04780cc000c0020048005700000084009001000e402e40a4014e0306032c0a98185030806080c0801b006e001400a0122⟩, ⟨0x6bd747c10007883b01ca0d005a82a413208703400c0048019,15,0x32405f817d0334039403001170202047c0bf017f02a206140c200d2⟩, ⟨0x6bd747c10007883b01ca0cf05a82c015809904381a0048019,22,0x6681ae00780228038805400a601880e480df02fc060c0a88185030801bc091006c02fe02e005d0141⟩, ⟨0x19e605a826410e028,3,0x4040310060⟩, ⟨0x6bd41e80f107603941880b505782a4132087,6,0xaf811501c0045c080811f⟩, ⟨0x1a9dd1f04001e20ec05a82b014009904381a009a019,57,0xee00f80334087803c01140178038805400a60730097009a015e032800001890100036c0150006004a013802380150030005805280ac039400300e580df029c060c0658151030a061000d803701a406b0002801400de048805c00ba039001b0053004602fc05fc0c10181⟩, ⟨0x37ae0ac026811406a02d012007403200c,5,0x210130012c01b0153⟩, ⟨0xd0908b01e20cf05602a410e02e,4,0x24e01e806c0080⟩, ⟨0x6bd42000fd07603941aa0d006202b015209d04a013405a024,13,0x560182024009a017601f604380a3014e0306054c0c28184⟩, ⟨0xd4ee8f82000f105602801320870340134080019,42,0x10807000e603280e801410158006807e80470092073804d00af000006240078007007a02180e681c8038e01b0091014e0306032c0a88153030a06100c10181003600dc0bf017f000a00500530046⟩, ⟨0xd4ee8f82000f105a02b4132087034013405a019,43,0x5180c580ca024a045801600b903140334009009a015e023802f800003120394034011f001e001c01e8086029c060c065815102a806140c201820302006c01b817e02fe001400a0179019205e803b8046⟩]
def os : List (Nat × Nat) := [(409,0x6b2747c2a011888b43b810007883401980c804c021c09a04802000b4050019), (410,0x347c128054829c10e06801800a4048019), (411,0xd1f09203500e807282c01520a604400e4052019), (412,0x1a9dd1f088835c1aa0d403a01600a904c021c0d004d01680a4032014), (413,0x1af5d1f09203500e807282d41600a90530220052027), (414,0xd4e87381ce0d0065021c0e004e), (415,0x6a7747c2220e706b83541a807883401940a904c021c0e006802680b4052019), (416,0x1ac9cf30a804c825812408843f010007883941980b502680e40520270120064018006), (417,0x1000788320180098024010005a019), (418,0x12e09201a00c806002c015a048020006402a00c), (419,0x1ac9d1f66304b824808003c41a00ad05481c009a0400120064028006), (420,0x10007883201800980268120080019), (421,0x35ea22d11084001e20e106803341900b005682a410e070026012008002c), (422,0x8003c41900c004c0120080019), (423,0x3c41b80cd05a82b414009d04a022010e04c), (424,0x6a77424100076028013208f0438130032015), (425,0x6a77424100076034016a0b0050026410e04c01800b4032015), (426,0x35ea0f107683340d004401800b404800c), (427,0x6a7747c10007882801320870340130032015), (428,0x353ba3e07882c415809904381a003200c), (429,0x7c83c41d00e706782dc132087), (430,0x6bd742410007c83c41d80d006782dc1600ac04c821c052027), (431,0x6a7747c10007883b01880ac054026410e068026009003200c), (432,0x35eb9e60f883b01a00ce066831014004c016808002800c), (433,0xd4ee8f82000f107603381580a004c821c0d004c024009003200c), (434,0x3593a3e08003e01e20ec06683101580a9050026410e0680140090032014), (435,0x6b2747c10007c03c41d80cf06683101600ac05482801320870340090032014), (436,0x6a7747c10007883b01580a004c821c0d004c024009003200c), (437,0x353ba3e08003c41d80ac050026410e068026012003200c), (438,0x6bd44b00ec074034019a0b005682a4140088043813006a025), (439,0x6a7747c10007883b015a0a9050026410e04c014006402800c), (440,0x1a9dd1f04001e20ec06402b41520a004c821c098048020006402800c), (441,0x6a7747c10007883b015a0a8050026411e087034013003200c), (442,0x1af512487c02000f106682b415006801680a4032006), (443,0x1af5d1f088443a1f008003c41d80cd05802a013208e046021c0d004c012006402800c), (444,0x6a7747c10007883b01900a004c821c0d004c024010003200c), (445,0xd7ae8f81e20cd0540280132087034013003200d), (446,0x7c41d80d006683201600ad054828013c099046021c09802c), (447,0x353ba3e08003c41d80c8050026410e0680260120080019), (448,0x1a9dd1f04001e20c8050026410e0680260120080019), (449,0x1b67cf307b039c1a809603c81da0d006783301940bd05a82b013a088043813805a00c), (450,0xdb3e7984c812c07903b41a00cf06602d41600ac050027413208c043813805a00c), (451,0x1af507883b415804d01a80b4032006), (452,0x9904580ff07a02f016a0a404c8250124034), (453,0x359226407883b41ca0dc06783301780b504c825012408e0270134068006), (454,0xd4ee7981e20ed05a82c01580a004e826410e068026810005a019), (455,0xd4ee8f81e20ed05602801320870340134080019), (456,0x1a9dcf304001e20ec0720330158087034013405a019), (457,0x6bd747c10007883b01ca0d005a82a413208703400c0048019), (458,0x6bd747c10007883b01ca0cf05a82c015809904381a0048019), (459,0x19e605a826410e028), (460,0x6bd41e80f107603941880b505782a4132087), (461,0x1a9dd1f04001e20ec05a82b014009904381a009a019), (462,0x37ae0ac026811406a02d012007403200c), (463,0xd0908b01e20cf05602a410e02e), (464,0x6bd42000fd07603941aa0d006202b015209d04a013405a024), (465,0xd4ee8f82000f105602801320870340134080019), (466,0xd4ee8f82000f105a02b4132087034013405a019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 409 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1d38e3470436d1b40d9c6c83601ab8c704ec25a12988f847021a10c082440c1e50f107683a41cd0de86f034018c0ad049823a11c08c84482000f8070831c1800b4057828c136090023011406a03401980c8062030016809404602000f8078026011008003c01c006 else (if page<2 then 0x3dd9ee4f6e7b53d89e70f247863c01deceec76b3ab1d38e6a7253901c48e2270e3839be4da66cb3651898bea5f22f897b8ba65d12e6169cb4a5a22c41614ad85582a394d0a5652a292948c9e0479234916089642420f907482840d2038fe87f23f41f90fc47b63d9 else 0x7883c2ddcae8973e39edccce5570ab765ba0d856bfb4eda60cfe67331a98a0c4b621b0e9854c2660baffd7a0bcd5e42ea973eb9e5ceae39710b7f5b62a89538a93540a80133897f4bf25f52f89654b1252d2368dd46da32116c891444221909e83540f1fd8fb07d2)) else (if page<5 then (if page<4 then 0x94a498a45f22e90dc8663ff1bf8d9c6c63611af8d3c67232f14b8a4c51627513489744b225712a893c4361f90f6879c3be1dd0e9874433a1710b785ac2b21550a6852428a12907f83e41ea0e5067832c031ff8fd17e63ef9f78fac7d33e59ebcf5a7a7bce1e66f2c else 0xaa8d542a9d54caa054fea29508a80534297d4baa5b529692d484a39d1c68d3460a29512e88d444a2150f286342ea0cd06282d410a0650167c33df9eecf5a7513a39cc4e567153879adccb265731c9894c0e60530097fcbee5ef2ef975cb925b72be95e4ae657129f) else (if page<6 then 0xbec5f5af997cabe45f1ef8d7bbbd65eaef557a9bd45e9ef39794bc2ddd6ed9768bb3dd8eec175dbae5cbee59729b935c7ee35714b895c3edd56d9b5eda92d1766eb2f5976cb964cb1c58bec57618b0157f2beb5d5add56e6b6b5b1acbd5f6af9560aaf5576ab5556 else 0x1921c90647b22d914c8564132058efc75e3931a58bdc5de2d714386fc34e0d6fd97e5bf25f86fbf7de))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 6, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6125 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 390) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg390 : ∀ k : Fin 1, 6172 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 6226 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (390+k.val)-6172) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 391) : 6172 ≤ seedRef (i) ∧ seedRef (i) < 6226 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6172) := by
  have h := origin2Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6172 ≤ i) (hi : i < 6226) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6172) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6172+(i-6172)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6172) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg391 : ∀ k : Fin 3, 6226 ≤ seedRef (391+k.val) ∧ seedRef (391+k.val) < 6310 ∧ seedMask (391+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (391+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 391 ≤ i) (hi : i < 394) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg391 ⟨i-391,by omega⟩
  rw [show 391+(i-391)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg394 : ∀ k : Fin 5, 6310 ≤ seedRef (394+k.val) ∧ seedRef (394+k.val) < 6378 ∧ seedMask (394+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (394+k.val)-6310) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 394 ≤ i) (hi : i < 399) : 6310 ≤ seedRef (i) ∧ seedRef (i) < 6378 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6310) := by
  have h := origin4Pg394 ⟨i-394,by omega⟩
  rw [show 394+(i-394)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6310 ≤ i) (hi : i < 6378) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6310) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6310+(i-6310)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6310) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg399 : ∀ k : Fin 10, 6378 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 6434 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (399+k.val)-6378) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 409) : 6378 ≤ seedRef (i) ∧ seedRef (i) < 6434 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6378) := by
  have h := origin5Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6378 ≤ i) (hi : i < 6434) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-6378) := by
  simpa only [show 6378+(i-6378)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt5 (i-6378) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6434, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs391 : i < 391
  · by_cases hs390 : i < 390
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
  · by_cases hs394 : i < 394
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs399 : i < 399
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 58 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 58, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State6]
  by_cases h : i<6434
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6434 < 58 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6434) hj
    change Sat f (wantedMask (i-6434))
    rw [q]
    exact outGood f good _ hj
