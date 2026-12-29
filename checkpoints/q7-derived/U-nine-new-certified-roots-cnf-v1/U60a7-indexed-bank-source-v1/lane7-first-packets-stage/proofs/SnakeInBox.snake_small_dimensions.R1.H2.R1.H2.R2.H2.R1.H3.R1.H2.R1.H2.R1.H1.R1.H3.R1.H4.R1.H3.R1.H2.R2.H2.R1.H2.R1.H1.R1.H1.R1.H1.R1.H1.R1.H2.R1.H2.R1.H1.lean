import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0x54012006, 0x6f5c0ca0440148050018006, 0x5401a006, 0x7401a006, 0xb401a006, 0x13401a006, 0xe806402a006, 0x1a806402a006, 0x2a806402a006, 0x1a807402a006, 0x2a807402a006, 0x9402a006, 0x2a80d402a006, 0x11402a006, 0x1680a404a006, 0x1a80b404a006, 0x11404a006, 0x2a813408a006, 0x10e007, 0x6f5c0a00300100038018008, 0xdebed9f3cc26412c09201c008003901840b00500168070018008, 0x6f5c0a002f010007c018008, 0xdeb813c09a030010007c018008, 0x6f5c0c204f0178080018008, 0xdebe84811e0870280080018008, 0xd1f04601f20b9054807c028008, 0xcc6046013005801c0080028008, 0xd1f04a01f20b904c80bc048008, 0x679823009803c8154070008, 0x32009, 0x52009, 0xdeb82a40c2009, 0x6f5c0b803c010007402800c, 0x6f5c0fa06d010007402800c, 0xdeb828413e07d030807402800c, 0x6f5c0fa06101a807403200c, 0x4b015806c01e00b404800c, 0x97025806c01e00b404800c, 0xa603300d805c028013408800c, 0xa603300d806102a813408800c, 0xa603300fa065030813408800c, 0xd4e853019806c02e013c09400c, 0xa603300d206502e014009a00c, 0x11a00d, 0x2f813c09600f, 0x46013005701c0080032014, 0xcc6092023007903080e0032014, 0x1b6707001f00c205802a814003a014, 0x663023009802b80e0040014, 0x13405a01f40f203801a80b4048014, 0x9a02d00e803c01c00d4048014, 0x13405a01e40ca03c01c00d405a014, 0x17403a015, 0x66014009904b021c0b2015, 0x12a015, 0x46013005801c0080032016, 0x4d80ec03e01c00dc04c016, 0x1b807c032017, 0x4c8164032017, 0x2b80dc03e017, 0x17c03e017, 0x10007c83a01ca0d505c026410e018, 0x8b41f20d505c026410e018, 0x6798130018, 0x6798142018, 0x492018, 0x13405a01d0070035016809003a019, 0x37ae05c01a80b403a019, 0xdeb82600b005001c00c003e019, 0x46013007902b80e003e019, 0x46013005801b80d4040019, 0x46013005802a80e0040019, 0x6798042019, 0x68f82500b4054019c05a019, 0x46013006102b80dc06a019, 0x2300980308154070019, 0x4901180308154070019, 0x25c1240380072019, 0x5801c0080030815409a019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x920132019, 0x679803c01c, 0x679813801c, 0x1e80d405a01d, 0x30817409a01d, 0x5801c0080030817809a01d, 0x13a01d, 0xcf3028813c01e, 0x3f80fc06e01f, 0xb003800c205e02e01600a0020, 0x6d9f53a16007883b41c00ad04001840b0020, 0x6a742c00f106882000b0020, 0x67980c2021, 0x2500a801c00a404c024, 0x5481a4052025, 0x1a40ca025, 0x14a025, 0x1a40ce027, 0x14e027, 0x19e607c826410e028, 0x5c02a410e028, 0xcf302e010e028, 0x6a01d00a90530290110028, 0x6798150028, 0x4b2028, 0x1a4062029, 0x5481a4072029, 0xd7a81e40d2029, 0x1b670f803e41e40f10760340152029, 0x960152029, 0x6b01d80bc05682a811802c, 0x6b01e20cd05e02b414802c, 0x684815802c, 0x4ba02c, 0x3e80f406a02d, 0x7682b411a02d, 0x5e82b414a02d, 0xa804c8258124033009c02e, 0x4c825812401840a202e, 0x684815c02e, 0xa804c825812403c41a202e, 0x68f8168034, 0x4ca034, 0x3c81d40aa035, 0x68f816c036, 0x3f81e40ee037, 0x19e609403e41720a805102640ce038, 0x679849012805402880ce038, 0x9240b2039, 0x9640d2039, 0x19e605102840f2039, 0x172039, 0x2040fa03d, 0x6f5c10007f03b01b80bc03e, 0x2040fe03f, 0x600284132040, 0x6a68180040, 0x1a40ca045, 0x18a045, 0x11683b01c80d006683201600ad050022010e04c, 0x8b41d80dc066831011804c, 0x11083b01b80d0067033411804c, 0x7301e20dc066831015a04c, 0x6a7419804c, 0x1840a204d, 0x3e81840ba04d, 0x66832c18a04d, 0x3c41d80e7070034019e0a9046021c0e004e, 0xe703b81ce0d0067832810e04e, 0xe703b81bc0d7068033c10e04e, 0x6a7419c04e, 0x1840a204f, 0x3f81840be04f, 0x96419e04f, 0xd4e89904b024807883bc0c2051, 0x1a2051, 0x6b241a8054, 0x6b241ac056, 0x3c81840b2057, 0x7081840ba059, 0xd6487e02000f907402e00c2059, 0x1b2059, 0x1ba05d, 0x1fe0f907883a01c20d805c02800e0060, 0x22d08003841b80d80680248114060, 0xf004001fa0e106a8340132060, 0x36ce1e008003c81c20d806a834013e060, 0xdb387c42000f907903a01c20d806802e0140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x2a012e03e4172060, 0xcf307802000e106b83541a0060, 0x6bd41c0060, 0xd7a83e0102061, 0x6f5c4620e0068028011c061, 0x9241c2061, 0x9601c2061, 0x9741c2061, 0x6bd40cc064, 0x6bd41c8064, 0x1b40d2065, 0x6bd41cc065, 0x6bd41cc066, 0x1bc0d2067, 0x1dc0d2067, 0x1d2069, 0x1da06d, 0x2000f107283401700ad0548298110070, 0xf804001e20e506802b4152070, 0xd7a87c02000f70778340152070, 0x10007e83c41d00d506682d415a070, 0x1fa0f907883a01b00d506802e015a070, 0xd7a87c02000e8073838415a070, 0xdb387c02000ec074038415a070, 0xd7a87c02000f10740334160070, 0xd8589904b02480f804001e40f10740340160070, 0x6d9c162070, 0xfd07c83c41d00d806682e016a070, 0x1b6711603e41e40e806c0340170070, 0x11803fc1f20f10728340170070, 0xdb387c02000fd07403941a0070, 0x7c01e20ee07603a01a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x542070, 0x1b6707e03c80f8072, 0x35ea073, 0x1ea075, 0x6d9c1f0078, 0x6bd40fc07c, 0xd7a83e01c0081, 0x202081, 0x8a41d80d005e02c015a0a40500230110087, 0x264112087, 0x970112087, 0x116087, 0x8b41a00b00538280118087, 0x88c1a00af0548280118087, 0xf883401600ad04f026411c087, 0x27c11e087, 0x2bc11e087, 0xa804c8258124033011e087, 0x33c11e087, 0x126087, 0x4f826412e087, 0x6b826412e087, 0x146087, 0x5782a414e087, 0x7382a414e087, 0x5b82bc14e087, 0x73833c18e087, 0x8a41a00b00500238118088, 0x9603500e80548298148088, 0x2000f907403601aa0b505682a414c088, 0x142089, 0x1a2089, 0x8841b80bc050027412808c, 0x8a01b80bc050027412808c, 0xd603b01780b005682a814808c, 0x11e08d, 0x27412a08d, 0x22306602b013808d, 0x2b413a08d, 0x37413a08d, 0x14208d, 0x9203300f907082a4132094, 0x10007e83d01e20dc06882b413a094, 0x11683e41e40dc06a831016a094, 0xea07481e80e106e0354188094, 0x22107a03901b80d806a8330190094, 0x11683d01c80d806b0354190094, 0x6c82e4132095, 0x6d81ec0be05c02dc14c096, 0x7601c00d906b0350190098, 0x492098, 0x5c82d4152099, 0x5c82dc152099, 0x7c82e4152099, 0x7c82e416a099, 0x7e02000f9074035416a099, 0x7c82e416e099, 0xfc04001f20e80728354170099, 0x7c83641aa099, 0x7083641ae099, 0x7c83841b2099, 0x679813c09c, 0x13e09d, 0x2f414209d, 0x37414209d, 0x7e82f415a09d, 0x37417a09d, 0x6e835419a09d, 0x7083741aa09d, 0x7e83841ba09d, 0x37c14209f, 0x5f82dc15e09f, 0x70837c1ae09f, 0xf004001c20de06e03601a00a0, 0x67981c20a1, 0x4520f207503981c80a2, 0x679b31a0a2, 0x8841e80ec07403941880a4, 0x8881e80ec07403941880a4, 0x8c01e80ec07403941880a4, 0x5a82b41520a5, 0x7282b41520a5, 0x5c82d41520a5, 0x150039416a0a5, 0x9641720a5, 0x8741ec0ee074039c18c0a6, 0x4b20a8, 0x5c82dc16a0a9, 0x7c82e416a0a9, 0x8841e20e506a833416a0a9, 0x7c82e416e0a9, 0x25c07c83801720a9, 0x6a815c0ab, 0x7b01f20f507683541980ac, 0x4ba0ac, 0x7883b419a0ad, 0x7883b41ca0ad, 0x7e83c41da0ad, 0x7883bc19e0af, 0x7883bc1ce0af, 0x4ca0b4, 0x7c83d41720b5, 0x7c83d41ca0b5, 0x7c83dc1ae0b7, 0xd7a87e02000f907403601aa0b8, 0x7e02000f907b03a01aa0b8, 0x26412e09201c00c0, 0x72835419a0c5, 0x3b41ca0c5, 0x3c41a20cd, 0x3c41a20cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x7e83e41ea0d5, 0x3f41da0dd, 0x4041e20e1, 0x6bd41cc0e4, 0x1ce0e5, 0x7e83c41da0e5, 0x7f83e41ee0e7, 0x35ea0eb, 0x1b6708083e41e40f1, 0xdb383f81f80f2, 0x35ea0f3, 0x6bd41fc0fc, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae135, 0x37ae137, 0x37ae14d, 0x37ae161, 0x444199, 0x45a199, 0x4621a9, 0x4421ab, 0x4421ad, 0x43a1b7, 0x4421cd, 0x43a1cf, 0x45a1d3, 0x45a1d5, 0x45a1d9, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4421ed, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4381f9, 0x4401f9, 0x4441f9, 0x4501f9, 0x4581f9, 0x4601f9, 0xa804b8258, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x3781af5, 0x37adbc1, 0x6bd7593a3e078821c0e2069, 0x353ba3e07c83c41900a804381a40c8018, 0xd4ee8481f20f1064030015208703801a4030014, 0xd7a84001e20e806682e014009904a021c0e0018, 0x35ea1f107c83401520a004c825010e018]
def ts : List Step := [⟨0x1ac911683e41980a904c825010e06c026811003000c,12,0x5002bc04f80f8007e055c0aa017a02f205dc0210104⟩, ⟨0xd6483e41e20e806802a414009904a021c0e004d02200a403000c,22,0x1400af013e042c09c00c902de060006000bd019c01bc0bf815402f405e40bf0104029605340bc0177⟩, ⟨0x6a774240f907883201800a904381c00d2018,38,0x5b003e0056027c01a800b00a8005c02f8099015e04f409f809e030202480bf0003001c00dc0be8104002605500bd0179017801040a5814d02f005dc0ba801f00d801980200172⟩, ⟨0x1ac9cf303e41e20e806602e015a09904a01c00d8065030813408800c,21,0x5501f203080a1810900ae029404f80d0004e00a0014809301a205500bd0179029605340bc0177⟩, ⟨0x6a773cc0f907883a01700ad04a021c0e006c032811003000c,16,0x154042c061813f015e060c049017e008201000a5814d02f002e00bb8175⟩, ⟨0x3617a9dd1f03e41e20c8060021c0d2018,44,0x21a037402a80c601be002803d807a00f804cc00e0105030800dc0000005025a01d005b808c00c405c40be01250304007c033014b002605340a8017a02f202f006780c702f605e00bb8175008401000b90173⟩, ⟨0x361626412404001e40f107403541a00b0054828013a09904a021c0e0028,20,0x1de01dc089006901c0056006d80dd02d405a40b300c601b001d008680f5025a05c403580cf⟩, ⟨0x353b9e615009904b02480788344018008,11,0x17c00c0099015e01ec09e813f02f405e40bb8175⟩, ⟨0xd4e89904b024807883a01a009e04c821c0e0061017808003e008,22,0x66012e01ba0248070809d0126026400b001802f405e4063817802ee05d4096800500e805c40678013⟩, ⟨0x3617a9dd0909201e20e8050026410e07903800d4050015,45,0xa001c8028401b0156002a037003c807a0310017c057814501ac06180c380f5021a015002a809f001400340008037029a03440bd0179018e05e00bb8175025a04cc081006800d405c8002807402e201ac0678013⟩, ⟨0x35920fd07c03b01a00b005682a414009d04c821c0fe06903200e006e01f,29,0xab0214045005800d501ac0220050003d0078058801c80d70174019009000b5016c054c0bd017901b00200069817802ee03d4088005b⟩, ⟨0xd64e7981fa0f8078834014009d04c821c0fe07003480dc048014,38,0x7f00a701e005a00b48114018805140578020000002300c50054022003d402c80da01c405e80bc80bc018e01a80430068000a01d00098130025a05c4035806e01a605e00bb80cf⟩, ⟨0x36ce25807e83c41d00e106a8340132070,10,0xb18169015003100598145026004b40b880cf⟩, ⟨0x1ac9cf303e01e20d0050026410e07003480dc06a014,45,0x8d0000047801000b1015e0630090009f016c01f806900340066015806f00550218062c05e000501a804c00680032020401a80a9017a02f20040009808600d001d0068814d025a05c4035806e01a605e00bb80cf⟩, ⟨0x1b0bd4ee8f81e20c8060021c0d2018,34,0x1000af030e04fc0c68189000a01fc03e013300e8040c081017100d401a0035806e01a6061402000410084004c0b9017302f005e80bc80bc019e05ec0bb8175⟩, ⟨0x353a0f80788344040019,12,0xbc014806a80d302f005540bd0179015e04fc0bb8175⟩, ⟨0x353a0cc030817c09e02000e805001e00c,12,0x4400a806a002d013605500bd017902ee05d402b8092⟩, ⟨0xd4ee8f81e20d104c821c0d2019,66,0xad816b01fe042009b00e8022c041c03f80390112027c05000d400a00144041803b010e017002c01900176019005a80b6004200ac0718057000e016802a0017002801b0033014b031e01e800c000601320248057813d027804fc04f00e5002605340bc015302a805540bd017902ee05d405e001e009205c80b98053⟩, ⟨0x6f5c0d20650148050018006,2,0x1008c⟩, ⟨0x2a003480a404a006,5,0x17100e804940078061⟩, ⟨0x347c25809404001f20f107403941a00c4038019c052019,12,0x2ce04740668122026a04bc025012d00e801c00b880cf⟩, ⟨0x2000f407883b01d00e50680310148070,3,0x59c08e80cd⟩, ⟨0x1af512e03c41da0e504080b404800c,11,0x21c0680026029002f40a6817801a205440bd0179⟩, ⟨0x6a7742408f043818403200c,11,0x26804c801901c205e80bc817702ea00780248172⟩, ⟨0xd4ee8f81e20e0050026410e081034806402800c,33,0x14e019603280b500b1032e04100928194011a02d405b0000032405e00a8017a02f202f000f0191015e03580c9806601aa05c80b980cf02f605dc0ba8013⟩, ⟨0x1a9dd0904001f20f107403401900a004c821c0e000d,22,0x5f0104011c036c092816902e204b8062807300e8024800280060058004c06780c702f005dc0ba80d8⟩, ⟨0x6a7747c0f1070032014009904382040d2019,22,0x83009f00f805c00048008016206600cb819901aa03580b9801302f405e405e017b032202bc0bb8175⟩, ⟨0x1af5d1f0a803f010007c83c41de0d504c821c0d2008,19,0x4c805c807a010200700820086032604dc084806601ca004c0b9017302a005e80bc80bc⟩, ⟨0x6a7747c23008003c41c009904382000d2019,32,0x25a05c402e806b00a401b8069819b013e013c04900ce018a03340aa817a02f202f006780c702f605e000f004902e405cc0c880af02ee05d40b50170⟩, ⟨0x3593a3e07c03c41a00a004c821c0d2019,16,0x31a002003f807c02060408035006800dc034c009817202e605e00bd8177⟩, ⟨0x353ba3e07883801900a004c821c0d2019,18,0x58819703380668057817a02f206640a5819d029a05e00c8817b02ee05d405e0173⟩, ⟨0x1af507c83c41d00e106c03401700a004902280e0060,10,0xa200a7029c033406480a60154052c0a68178⟩, ⟨0x1a9dd1f03c41900c004c821c0d2040,39,0x80460008016a01f00408105020802180cf810b016406780cc8066029606740c880530114036807100e5002605c80b9814d02f005400bd0179017805ec0bb8175031c05d80ba008b⟩, ⟨0xd64e8f849010007c83841a00c805c82a01440700348180032006,32,0x1fa050009a00ae013e01f00b18009001000dc0b481920186051c05a80b9010402180a8017a02f205dc05e006a02e405cc096800500e805c409280cf⟩, ⟨0x6b2747c24808003e41e20e106803201500a205002481140700348180032006,26,0xca008d016a02d800001920012027c0a0019f0342001403a019302e201a8092817202e605400bd017902ee02f0067801e⟩, ⟨0x6b241f20f107083401700a9050026010e0700348180040019,14,0x4f804802800290036819f00ce0368071014f02f405e40bb80bc⟩, ⟨0x3593a3e08003e41e20e1068032014009804381a40c0019,50,0x8e016101a4048009780ac008602d808b805a00a8023004680a0014800680000031008e0040004000500f801fc0968074024e04a405680860346068806d00e20026046c072814f02a405e80bc80bc019e05ec0bb801e009205c80b98101⟩, ⟨0x6bd445210007883a01c20d005682a4144070,6,0x8d00bf018605a00a5014d⟩, ⟨0x6d9f3cc1e008003c81c20d806a8340140060,4,0x218044c05480ab⟩, ⟨0x1ac9d1f04001e20e1068032014009804381a40c0019,33,0x700a800b802300a0015c05880d2809f003a04b4043017100d401a0035806e01a60690072801302f0053c0bd01790178033c0bd8177003c01240b90173⟩, ⟨0x6b2747c1e008003e41c20d506802e41440a004c0184032006,29,0x1410230034008b80240008016802a001a01400020025807c00fe049c094817202e605340bc00d1029e05e80bc8177003c04940598140⟩, ⟨0xd4ee8482000f907883a01c20d506803201700a004381c00c2019,35,0x4ec07d80fc01e603d807a00ea032e00140960073018a03340d2816802c805780af816d02dc05b0064813701ca004c0a680c702f005dc0ba81250166036405a0140⟩, ⟨0xd4ee8f82000f107083401900a004c021c0d2019,39,0x11002a0073014400680d280470010058803e007f0350049c09481a9013e034c026806e0108049403580b3034e03940098178029e05e80bc80bc02f605dc0ba801e009205c80b98101⟩, ⟨0x9741da08d,3,0x1d80968074⟩, ⟨0x53019806c030815409a006,3,0x480140006⟩, ⟨0x6bd742424807883b41c00c00348114018006,19,0x1f403a813901a00094039812d029004bc05b0011011805340bc00d102a205e80bc80bd⟩, ⟨0x353ba1212407c02000f107003401800700348080010006,30,0x99014600f4032c00b00d000a8025002b8027035a024c0030092017a033806280cd02e40534068815402f405e405e00c702f002bc0bb8175⟩, ⟨0xd4ee8f82000f106803201800a004c021c0d2019,34,0x888071012004b80398092000a0018086012b032e037806f80e101e402c40ad015902d405980d700af0354004c0bd017902f605dc0ba801e009205c80b98101⟩, ⟨0x353ba1215009203580f1060028401a006,16,0x23e01c80998125021c04e40b8805500e601d00490004000a001808c8172⟩, ⟨0x1ac91500970490221078838019a0c00348064018006,18,0x5b01920250002004f813300fa0134092806b027201380b8814f02f405e40578177⟩, ⟨0x1bd7cf307301e20cd05682840980350168064018006,10,0x2a8044021e0294048808d00000040004001e⟩, ⟨0x1a9dcf309903b01ce08003c41a00cd06402d415a0a104e026010e070034806402800c,33,0x1000190026004c80d3013a02680428084010c00c00260050013e03040680023022a015408600e5029a05e0068814f02f405e405e0101015e04640bb8175⟩, ⟨0x1a9dcf3099045a1ce0d606a835010007883b01a00c805a82b414209804381c00d204c016806402800c,27,0x398075812b00d401ac078800f00c60000046808f021c043c0d9801302f405e405e00c702f005dc0ba801e01da03dc0b00092⟩, ⟨0x2580d403a01ce0b505682a4110087,4,0x1ce01a4038011f⟩, ⟨0x1af5cf308743f010007f83b81ce0d506302a00d2024,14,0x30008600ca04e0092014901a601b8035017802a005e80bc80bc⟩, ⟨0x1a9dd1f08b444221d0fc06a02000f107603401900ad050826010e06902600b403200c,41,0x9c036a02580db00e9028c04e809f0090011e053008780c100aa027c0038009001806d003e007d0364004c0a6817802f405e405e017b02ee05d407680f7023205c80b9815902b405700ae8092⟩, ⟨0x1a9dd1f04001e20ec068032018009804381a4098019,27,0x4b40db8074036202480b2816902b005a80b70168036005680b301ae023201240b9001e035e0404067817b02ee05d40098173⟩, ⟨0x1ac9cc60a804b81f808003801800980348080032006,21,0xa30254006c069800800dc01f4092806b027201380b88178029e05e80bc80bc003c04040578177⟩, ⟨0x1ac9cc609644441f808003b01aa098034818404802000a0030010006,19,0x50808e8123011a02d805180000324006c0a7817a02f202f004200d300dc01ac0bc0177⟩, ⟨0xd64e8fb3182a012c88883f010007602600d20610280064018006,28,0x1460114093805400f8001c00401ba013e034c026819300d801b8042012500d605e00a7817a02f205dc05e001e009205c80b98101⟩, ⟨0x6a7454026412c092045a1ce07883701aa0d005a82bc128087034813405c029010007c018008,18,0x4b8146012a04c409d0078013203e800b80d300d801b80a6817802f405e40bb8175⟩, ⟨0xd4ee8f84b024811687383500f1068028410e069026806402a00c,34,0x7580e6024201a803401bc00f40058087805400aa027c03e007d000e00240040037002605e80bc80bc019e05ec00f004901da024c057811902e405cc0bb8175⟩, ⟨0x6f5f6cfa3e124021c0c204d01680a0032014,17,0x570088015003e001a024e034c017808600d401a008d817202e603940a7801e⟩, ⟨0xd4ee8f82000f107603401900c004c021c0d2019,48,0x328023405a80b60000034c0c9019300dc06f80de81bb012606e00bc015002f405e405e00af02d2059c0ae816502b005a80d8015a02cc01d00dc816e02d006b8080801e023206bc02480cf02f605dc08d817202e603940ba8013⟩, ⟨0x6a7747c10007883401900c004c021c0d2019,38,0x14809201a002d80970130025e06b40df812d037206c00b7015a02d005980d700af023206bc009811b01ca05340bc00d102a805e80bc80cf02f605dc0ba801e009205c80b98101⟩, ⟨0xd7ae8f82020f104c021c0d2019,30,0x3f803a024c015003e0007001000e000d808600d401a0029006e015e034c0a2814b0026046c072814d02f0053c0bd0179003c01240b90173⟩, ⟨0x353b9e615009201e20d1034806402a006,19,0x1b00358017030e015003e8007001005e80bc817702ea00780248099027a0018049013c⟩, ⟨0xd4ee8f854024808003e41e20e806c03541a20c0057821c068008,16,0x1d8039809681250272061c03e007d02e405cc077013f000c024809e0013⟩]
def os : List (Nat × Nat) := [(384,0x1ac911683e41980a904c825010e06c026811003000c), (385,0xd6483e41e20e806802a414009904a021c0e004d02200a403000c), (386,0x6a774240f907883201800a904381c00d2018), (387,0x1ac9cf303e41e20e806602e015a09904a01c00d8065030813408800c), (388,0x6a773cc0f907883a01700ad04a021c0e006c032811003000c), (389,0x3617a9dd1f03e41e20c8060021c0d2018), (390,0x361626412404001e40f107403541a00b0054828013a09904a021c0e0028), (391,0x353b9e615009904b02480788344018008), (392,0xd4e89904b024807883a01a009e04c821c0e0061017808003e008), (393,0x3617a9dd0909201e20e8050026410e07903800d4050015), (394,0x35920fd07c03b01a00b005682a414009d04c821c0fe06903200e006e01f), (395,0xd64e7981fa0f8078834014009d04c821c0fe07003480dc048014), (396,0x36ce25807e83c41d00e106a8340132070), (397,0x1ac9cf303e01e20d0050026410e07003480dc06a014), (398,0x1b0bd4ee8f81e20c8060021c0d2018), (399,0x353a0f80788344040019), (400,0x353a0cc030817c09e02000e805001e00c), (401,0xd4ee8f81e20d104c821c0d2019), (402,0x6f5c0d20650148050018006), (403,0x2a003480a404a006), (404,0x347c25809404001f20f107403941a00c4038019c052019), (405,0x2000f407883b01d00e50680310148070), (406,0x1af512e03c41da0e504080b404800c), (407,0x6a7742408f043818403200c), (408,0xd4ee8f81e20e0050026410e081034806402800c), (409,0x1a9dd0904001f20f107403401900a004c821c0e000d), (410,0x6a7747c0f1070032014009904382040d2019), (411,0x1af5d1f0a803f010007c83c41de0d504c821c0d2008), (412,0x6a7747c23008003c41c009904382000d2019), (413,0x3593a3e07c03c41a00a004c821c0d2019), (414,0x353ba3e07883801900a004c821c0d2019), (415,0x1af507c83c41d00e106c03401700a004902280e0060), (416,0x1a9dd1f03c41900c004c821c0d2040), (417,0xd64e8f849010007c83841a00c805c82a01440700348180032006), (418,0x6b2747c24808003e41e20e106803201500a205002481140700348180032006), (419,0x6b241f20f107083401700a9050026010e0700348180040019), (420,0x3593a3e08003e41e20e1068032014009804381a40c0019), (421,0x6bd445210007883a01c20d005682a4144070), (422,0x6d9f3cc1e008003c81c20d806a8340140060), (423,0x1ac9d1f04001e20e1068032014009804381a40c0019), (424,0x6b2747c1e008003e41c20d506802e41440a004c0184032006), (425,0xd4ee8482000f907883a01c20d506803201700a004381c00c2019), (426,0xd4ee8f82000f107083401900a004c021c0d2019), (427,0x9741da08d), (428,0x53019806c030815409a006), (429,0x6bd742424807883b41c00c00348114018006), (430,0x353ba1212407c02000f107003401800700348080010006), (431,0xd4ee8f82000f106803201800a004c021c0d2019), (432,0x353ba1215009203580f1060028401a006), (433,0x1ac91500970490221078838019a0c00348064018006), (434,0x1bd7cf307301e20cd05682840980350168064018006), (435,0x1a9dcf309903b01ce08003c41a00cd06402d415a0a104e026010e070034806402800c), (436,0x1a9dcf3099045a1ce0d606a835010007883b01a00c805a82b414209804381c00d204c016806402800c), (437,0x2580d403a01ce0b505682a4110087), (438,0x1af5cf308743f010007f83b81ce0d506302a00d2024), (439,0x1a9dd1f08b444221d0fc06a02000f107603401900ad050826010e06902600b403200c), (440,0x1a9dd1f04001e20ec068032018009804381a4098019), (441,0x1ac9cc60a804b81f808003801800980348080032006), (442,0x1ac9cc609644441f808003b01aa098034818404802000a0030010006), (443,0xd64e8fb3182a012c88883f010007602600d20610280064018006), (444,0x6a7454026412c092045a1ce07883701aa0d005a82bc128087034813405c029010007c018008), (445,0xd4ee8f84b024811687383500f1068028410e069026806402a00c), (446,0x6f5f6cfa3e124021c0c204d01680a0032014), (447,0xd4ee8f82000f107603401900c004c021c0d2019), (448,0x6a7747c10007883401900c004c021c0d2019), (449,0xd7ae8f82020f104c021c0d2019), (450,0x353b9e615009201e20d1034806402a006), (451,0xd4ee8f854024808003e41e20e806c03541a20c0057821c068008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 384 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x16f0b744c8262130096848e23a11c08d04401f70f707943c41e10ea872435e15a09c84dc262130097047823a10808304082000ea07183841b80d406002f41680ae051828814009b048011006c0330180094048023011008404001f00f004c02200f0070034014006 else (if page<2 then 0x464227d1108863eb9f48f267923bc1dd4e4a7123871c1cdfa6cb3651ae8cc06232f917b8ba65d12e79730b4e5a32b615a4ab252628b13d49e24e7237116089644021f107c8284071fd0f6c7aa3d11e58ec473e39e1c38e046ae3441a18cc865831c18d0c6062c30d else 0x7963c4ddcaec07493a41d12e7c7363999caae25712388dc2ae116ecb741b8edb56d9b695b28d8e6c1357da76d306913465a04cfe6733305944c6b62ab13d896c2761330457f4be15ed2f35772bae5d0adfd544a9e50027012f296d4b2252d28c94049da4652308dd)) else (if page<4 then 0x92d48ca43f21c90d485642520f8dac6ce35f1ab8d4469e33f19a8cc460a2f11508a5c4b621d0f387943ba1d10b985ac2b21550a9853428a129087842c2020ff07a831407e03b00c7fe3f45f98fbe7cb3e09f00f7e7bcbd89ec2f5b7ad3d4de9ef477a13cede72f35 else (if page<5 then 0xab3d582ab554ca8454029a1492a48520a8e746ca305112885434a18d0ba831414a08cfc27d13e49f0cf7e7ad3b69d2ce9272f3959ca4e2a70f3869adcd4e68932a98fcc4a61d3049814bfe5fb2f99794bc25df2e496fcb765b92cd9654b1e58d2bc95ccae252928f else 0xc52e29314789ec4e5fb2fcb7e4bf0df82fbf7debec5f5af957bdbde5eeef757b9bdc5eb2f577aabd4dea2f4f79cbca5e4ef23782bbc5dcaed1763b98dc6ae29712b80dbfed7b68bb29d932c7162bb0c580abf95f5af8d79ab935b9ada56c6b4d597abfd5f2af7579))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 59, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6125 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 379) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1.u60Bank77750) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg379 : ∀ k : Fin 5, 6226 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 6310 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (379+k.val)-6226) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 384) : 6226 ≤ seedRef (i) ∧ seedRef (i) < 6310 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6226) := by
  have h := origin3Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6226 ≤ i) (hi : i < 6310) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6226) := by
  simpa only [show 6226+(i-6226)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6226) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6310, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs379 : i < 379
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 68 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 4, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<68) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<68) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.u25State4]
  by_cases h : i<6310
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6310 < 68 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6310) hj
    change Sat f (wantedMask (i-6310))
    rw [q]
    exact outGood f good _ hj
