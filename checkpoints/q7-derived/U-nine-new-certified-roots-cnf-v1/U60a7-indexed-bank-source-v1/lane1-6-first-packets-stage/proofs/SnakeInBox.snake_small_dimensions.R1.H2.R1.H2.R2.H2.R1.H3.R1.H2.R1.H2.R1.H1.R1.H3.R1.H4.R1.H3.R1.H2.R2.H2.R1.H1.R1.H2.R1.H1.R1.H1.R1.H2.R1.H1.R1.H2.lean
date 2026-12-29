import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0xdeb89700a002d0100038010005, 0x19e608c02600b003801a8080010005, 0x6f5c0aa04401a80b4010005, 0x16005, 0x9401a005, 0xb401a005, 0x26005, 0xd4d69002680b403980a4032005, 0x5200d00550280124032005, 0x46005, 0x1a3e12e04b01680ac03e81c4048005, 0x1680a404a005, 0x11404a005, 0x4a00d003801680a404c005, 0x2a009401c409203801a80a404c005, 0x94019c09203801780b4052005, 0x9401a00ce03801b80b4052005, 0x4a00f206701b80b4052005, 0x24809602b00fa07103000b4052005, 0x94019c09203701a80c0052005, 0x37ae05502480d405a005, 0x2a812408a005, 0x35e80d4066032008a005, 0x35e9ac70a403841b20680338140092005, 0x2900790388154092005, 0xd850330098005, 0x7203501980c8056027011c044006, 0x118831814c096047022010e006, 0x6f5c0a002f010007c018008, 0x6f5c09e0490178080018008, 0xdebe84811e0870280080018008, 0x9401a00700300148098048008, 0x5200d00500248118088008, 0x5200d00570280124088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0xdeb83c01000710338160092008, 0x290110048014009, 0xcdd0460130035014807c03200f, 0x13c03e00f, 0x35c0af055029807e00f, 0x33cc0fd07c83a01c20b5054821c044018, 0x1a9c0640260090018, 0x6bd75380f90708364090018, 0xd806302dc1520a004c823810e018, 0xd406601d00d805c02c01520a4050026410e018, 0xd806b833c1700a6050026410e018, 0x11883601700b5050026410e018, 0x8b41b00d505c026410e018, 0xcf306601c20d505c026410e018, 0x10007c83a01ca0d505c026410e018, 0x67983300d806a82e010e018, 0x6798130018, 0xcdd0384142018, 0x6798142018, 0x492018, 0xd4d00e8042019, 0x6798042019, 0x2f012804001e40ce05801800a4048019, 0x1c80d4052019, 0x1c80dc052019, 0x4b806002c80e4052019, 0x3c80e4052019, 0x1a9cd0905001620800300120052019, 0xdeb82000f20670280124052019, 0x5200d006702b8140092019, 0x3c8164092019, 0xcf3028813c01e, 0xa0030008203e01a80b4052020, 0x50018008002080f0070020, 0xdb3ea6838010007902e015a021, 0x3f01f00e406a0330190074022, 0xcf36634144022, 0x1bd707802b80fe07103400bc054026, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x1a14cf386b81dc0aa047019c052027, 0x19c08e027, 0x1bc0ce027, 0x1dc0ce027, 0x14e027, 0x5c02a410e028, 0xd1f06b82500aa054827c10e06803380e005a029, 0xdb38a802e00f004001c80e2068033814005a029, 0x15005c0100071033814005e029, 0x1c4062029, 0x1c80dc06a029, 0xbc02000f207603a01a006a029, 0x25c03c8180072029, 0x331825c04c0180072029, 0x353425c0600180072029, 0x35380b10300120080029, 0x3881a4092029, 0x2e00f003881ac092029, 0x1af515005c010007c03881900a0029, 0x15005c010007f038819c0a0029, 0x25c0bc02000f207603a01a00c0029, 0x6bd75362a00b803c019c0cc04001c40c8029, 0x1af507801c40d2029, 0x7482a414e029, 0x960152029, 0x5681b405a02b, 0xd603b01780b005682a814802c, 0x684815802c, 0x4ba02c, 0x3e81c40da02d, 0x5e82b415602d, 0x97015a02d, 0x4001820be05c02bc1580a6050023808002e, 0x3591a14047821c09c02e, 0xd0906b81dc0aa054823810e02e, 0x684835c0ee05f02a410e02e, 0x6b817c0af055029811c02e, 0x6b81dc0af055029811c02e, 0xd0a679c15c02e, 0x684815c02e, 0x6a6815c02e, 0x3881bc09e02f, 0x3881bc0ce02f, 0xb803c00fa071034019c09e030, 0x68f8168034, 0xd4d6900168034, 0x4ca034, 0x34800ff06082fc138036, 0xd20684c16c036, 0x68f816c036, 0xd4d690016c036, 0x2f008003c81cc0d0038, 0x1a9a0e004001fa0a904e826408003a, 0x1a9cd1f830008003a, 0x1a9cd1f832009003a, 0xcdd833009803a, 0x6a6b47e03a, 0x6a7348203a, 0x1f40da03d, 0x1a9c0640300090040, 0x6a6f47e1c008003f81980b80568280098040, 0x2480e004001820b804e82640c0040, 0x2480e004001fa0c105c02800c0040, 0x4900e505482940c0040, 0x26412e09200c0040, 0xcc84001f80e506082e013e040, 0x2000f907403601aa0c105a82b4140040, 0xd4d07002000fd05c02b4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0xfd07a03b01c20d506082e015a040, 0x1b67cf307002000f206082e015a040, 0xd4d679838010007f82e015a040, 0x6a68180040, 0x26412e09201c0040, 0x15005c00fe071034019c0a0041, 0x1b6704081c80e2041, 0x6e4f6720fe07302040e2041, 0x1b9307c02040e2041, 0x1b0b0780380102041, 0xd7a83c01000680338140092044, 0x1af507c03c00f207103401800a0045, 0x33813c092047, 0x1bc0ce047, 0x18e047, 0x33018e08702b0138098048, 0x6a68190048, 0x1c40a2049, 0x3c81640ae049, 0x5c01e008003881b80ce049, 0x2c4152049, 0x6a6c1980c7043815809c04c, 0x1a9b067033009c04c, 0x1ac8067033009c04c, 0xd646a6c19804c, 0x6a7419804c, 0x6b1819804c, 0x7381dc0e106b833c10e04e, 0xe703b81a00cf065031811c04e, 0x10e83781a00cf066031811c04e, 0x1c40a204f, 0x5c01e008003881a00ce04f, 0x3881bc0ce04f, 0x35ea0f004001c40d004f, 0x3f81c40de04f, 0x5c01e007103701b00d0050, 0x5c01e008003881b00d0050, 0x6d9c1e007d03881b80d0050, 0x5c01e008003881b80d0050, 0x1a9b06703300e2051, 0x1a2051, 0x35ebac70fc04001d00d805c01e00ac054, 0x358e0e106c81e00ac054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x3c81640ae055, 0xd7a6b1c1ac056, 0x6b241ac056, 0x3f81dc0ce057, 0x1b2059, 0x1b0b07001980c8060, 0xd8583800e6060, 0x1b0b07f83800f8060, 0xff07c83a01c20d706802d4140060, 0x35ea0f907403841ae0d506802e0140060, 0x4001fa0f907403841b00d506802e0140060, 0x4001f20f407403841b80d806802e0140060, 0x33cc1e008003841b00d706a8340140060, 0xd7a87802000d706a8340140060, 0xf003f41c20de06c0340140060, 0x26412402c4152060, 0x7802000e106f03701b0060, 0x6bd41c0060, 0xd9c6c2c1c0060, 0xdb36c2c1c0060, 0x1b0b07c01e00cc064, 0x6c2c2020f907903840cc064, 0x6bd40cc064, 0x1af507f03e41ea064, 0x1ca065, 0x1b66d9b83940d4066, 0x6bd41cc066, 0x1dc0de067, 0xe6067, 0x5c01e008003881b80d8068, 0x1b65d9c83e00f006a, 0x36ce06b, 0x1f40ea06d, 0x1da06d, 0x1de06f, 0x1b0b07c0380102071, 0xdb381f80f8072, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0xea073, 0xee073, 0xdc983f81f8073, 0x35ea073, 0x2040fe077, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x6d9c1f0078, 0xde06e4c1f0078, 0x1f2079, 0x6bd40fc07c, 0x6bd41fe07c, 0x6f041fc07e, 0x1fe07f, 0xd7a83e01e0081, 0x202081, 0x8b41ae0d006302c015a0a60500238110087, 0x2a4112087, 0x116087, 0x87418c0b7054826411c087, 0x29c11e087, 0x2bc11e087, 0x33c11e087, 0x126087, 0x6b82dc12e087, 0x146087, 0x6a01d00b805782a4148087, 0x5782a414e087, 0x5b82a414e087, 0x31c14e087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x6b833c18e087, 0x8701a00b00500238118088, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0xd403a01700b00548298148088, 0x22d070828412408a, 0x22906602b013808d, 0x22d06602b013808d, 0x2b413a08d, 0x96435c0ff05b82bc15408e, 0x1a208f, 0x492098, 0x7e02000f90728354152099, 0x2a013206d01ca0d505e02e016a099, 0x7083641aa099, 0x7c83841b2099, 0x679813c09c, 0x7e830417a09d, 0x7e83841ba09d, 0x132097014209f, 0x6082fc15e09f, 0x70837c1ae09f, 0x67981c20a1, 0x6a681c20a1, 0x7282b41520a5, 0x7282d41520a5, 0x3d41ca0a5, 0x2c415a0a9, 0x7e02000f9072836016a0a9, 0x7c83a41ca0a9, 0xd7a83e41d20a9, 0x6a81580ab, 0x6a815c0ab, 0x4ba0ac, 0x7e82f416a0ad, 0x1620af, 0x6082fc16e0af, 0x7f830417e0af, 0x4ca0b4, 0xfc03f41f20e807283841b00b8, 0x7e02000f907a03a01b00b8, 0x4041fe0bf, 0x77837c19e0c7, 0x7281980cb, 0x3dc0fe07803bc1cc0ce, 0x3841a20cf, 0x70837c1ae0cf, 0x7c83841b20d5, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x1b6708083e41e40e1, 0x1af5d1f84041f20e1, 0x1ce0e5, 0x3b41d20e5, 0x3d41d20e5, 0x1d60e5, 0x1e60e5, 0x22107f03f01e40ea, 0x22c07f03f01e40ea, 0x4041fe0f7, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae171, 0x37ae179, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4421ab, 0x4581ab, 0x4421ad, 0x4521af, 0x4581af, 0x4581b5, 0x4461c1, 0x4581c1, 0x4621c1, 0x4421cb, 0x4521cf, 0x4381e1, 0x4461e1, 0x45a1e1, 0x4601e1, 0x4521ef, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9944ba259, 0x542259, 0x34259e7, 0x347da13, 0x3481a15, 0x35e9ac9, 0x3671af5, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x6f5f6160f807801c40cc06402480e0052019, 0x6f5f591a120d403a01c20d806b83541980b805a82b41520a004381c40ce060026012404000c, 0xdebebd358f9bacc60a801f20e106c83301900290100064018005, 0x1ec0f2070835c18c0a604f8238110087, 0x35ea0f907903541a00cf06603181700a905002380c004e, 0x1bd7db3ebd35340f007403841aa0cc06402e01580a904381c40d80660320124074019, 0xd0908b01dc0ac054823810e02e, 0x6bd045a14807083301900b8044021c0e20680260124030008, 0x6b201c20d806b83541980b0056028011c088043818009c04c, 0x1bd707803901980c805c02a410e03a, 0x36cbaf50bc03e01e0068033815c052019, 0xd1f06a02500e807282e015a0a904381a005a019, 0x6b241c20d006783301700a004c822010e0560270130090018, 0x6d975ea25c0bc03e01e007603401800b0029, 0x6f5f47c0f007283301900b805682a410e0710300144098048, 0x1bd7d7ae8f81e00e505c02b4152087038814005a019, 0x6f5f47c0f007283301900b805682a410e0710300130090019]
def ts : List Step := [⟨0x1af5d4e67983500f207803841900b805682a414808704081c4090018,15,0x55c0a68095005e02240168126013403d807b816d01d60478091802c⟩, ⟨0x37afa3e07803941980c805c02b41520870388180098048,42,0x6f812500c4040803500e100ea037002a806000ac02e805c0182030205fc090016700cc05280a5810701b20500056816f003600000b4016902d803ac069006400a6036c09e00e002da05ac05600a4⟩, ⟨0x1bd7d6489701f00f207803601a00cf06602dc14c0a0044021c0ec071037019c0c004e0260120052019,28,0x19e057c073001d020004d807080a301860378031017b01ec037c000814a029605bc00d800002d803ac069006401c005b40b580fe⟩, ⟨0x6f5f593a3e07803941a00cf06602e01580a904381c40c00590270130090019,46,0x8d010e021403980b1800c019804c00908122021804e80930184025601d403f805000a201340290012001e00fc06280f9028a0518083814002da03ac03200db02780478069016b02d004a4006806902d2014c00000fe⟩, ⟨0x6f5f6cbaf507c03c00ce05801800a4048019,8,0x7803d806f8145029605b0070016d⟩, ⟨0x1a3e09402a414e08703400b4052019,6,0x1f007f001e04100290000⟩, ⟨0x1b67d1f06a02580f907403941c20d806803301700b005602a414c08e04381c80e2060,22,0x8d010e021403980b1800c019804c00908122021803e408f016802520034034816900a6000009d0140⟩, ⟨0x6d9f539a120a002c40e40710300120052019,3,0x268020805d⟩, ⟨0xdebea6f47c0f007283301700ac054821c0e20600288130090019,48,0x6016c03d0117024206200860126030c061407f00bb016402f007c8027000a00200a20146020e015c0b7801b01a4036c09e004a0202002c094800d000000ec0b4018700d201900a2818901d605b40b580ac02d202b40a40053⟩, ⟨0x37afa3e07803941980c805c02a410e0710300130090019,64,0xe4049c096007502a8054403f804d02c60588009000f025e045c01e80e6022601e8006008d024204300448126013403d80100055031406240c3803b01f2009c00580050010059c0330145028c05200a50107028002b40b4016d01d6034803200db02d602b0052013c0252001c0068069030605a40298000⟩, ⟨0xdebed97593a3e07e83e01e00d006782e01580a904c821c0ec06803381800ae018,33,0xcf026405740bb814d005c0134019003500fe003c06000c500260168060817e01be00000298145029605b0070016d023c03480b58168025201a40b480fe⟩, ⟨0x1bd7d4de8f81e00e506602e01580a904c821c0e20600288130090018,47,0x43c08580d00234059009700cc025e00ac06c013a005a04980c600c402fa03f805d80b2017803e400580d9015a05bc00d806401b604f008f00d202d003c807980e6002800e40298146000001a40b480eb028005b40b580ac⟩, ⟨0xdeb83c01980c805c02a410e071030013009003a,39,0xac0970126011c03d804c8055031a03980790014005800e40c580690252060c06d806401a403ac0b6816802d605a405600840148002c000016700cc014c0a3014a027805000bd00ad⟩, ⟨0x1b0b15005c01f00f007001c40d0064030014005a029,5,0x5501c8031806380d4⟩, ⟨0x37afb0b07c03c00e20660320124052019,3,0x1000b880d5⟩, ⟨0x6f5f727a9a07c03d01e00ec07083541700ad03881a00ce04f02480c0032008,12,0x12803b804b80440138009405980a000f205240a500a5⟩, ⟨0x1bd7d7a68f81e00e506602e015a0a904381c40c004c02480b4040019,58,0xba01430230050808800cf019a04240ae00b101f0042009b01350156064406100190086064008f818f027c04f4092802002f8061c00380f9004e002c002800802ce01980a2814a020e036409f814000ae05c000d80a8017e02b800500a500bc014c0a48000015805ac0b40169⟩, ⟨0x6f5f6160f807001c40d40670300124052019,6,0x2100df01c8034c0b780a5⟩, ⟨0xdebeb233cc0f807803a41ca0d806b83541980b805682a410e0710300130092019,41,0x174028604600a10110019e0334084815c016203e00840136026a03f80558191027c04f403280f9004e002c0028008027e050002b81700150017808f81930320036402f814a0036000002980ac⟩, ⟨0x37afaf4d2068481f00f007283301700ad054821c0e20600260124040019,42,0xb9000600f6008400a803e00a4020008601060328006408f81930184010c0c800f9004e002c0028008028a041c06c8057003602a002f814a024002fc057000a014a01780298149000002b00b58168⟩, ⟨0x6c2f5342a00b803e41e00e807003601aa0b505682800e2064030014005e029,6,0x480097013a03dc02b00c6⟩, ⟨0x6f5f5e80f007283301700ad054821c0e20600260124074019,71,0x3a806580c90038035809a8172032c046c02280ab018a030800f001f004800880118006001c01ec03e0021002000f803a8052010004080860106024a0654035019202d005a401d0086015802fc0b5810101f20004013800b000a00200b38066028a041c06c814000ae02b804380ad02e0006c054005f0294048000500a500bc014c0a48000⟩, ⟨0x1bd7d7a83e01e00670280124052019,4,0x8403bc07b016d⟩, ⟨0x37afaf5d1f06b01e00e505c02b41540a904381c4092019,32,0x25401a007100e6016e02e403d0078002a01d403f818002d200000a2814a0280015c054005e02da03ac0830102024c066006d813c014a014c0900107⟩, ⟨0x37ae0f007283301700ad054821c0e20600260124074019,52,0x1e6022803c809a0154018c09a80ca018603000560086021a0664094015902a605440b2816402c402f408100be0274049807881980086036c06900eb02da065c00500fa01fe00000b380660292052808380d90278050002b80ae014a01780298120⟩, ⟨0xdebea6b47c2a013206d035c0f007283541700ad053026410e08003c81c40cc04f02480e805a029,24,0x22a01e8036005900e603f407480e800ec012403b80b601c601ac05d00b8001600000a580d9014a017c0a5005e⟩, ⟨0x6e4f6cfa9acf307001f00f205c02b4102071,4,0x12e025404e00f7⟩, ⟨0x6bd039c14807703841980ca04381e40d00500270130092008,11,0x9405100a60160030809a80fe015e02ac057016b⟩, ⟨0x6f5f535a3e12c86d035c0f007283541700ad053026410e08003c81c40cc04f02480e805a029,4,0x2cc066c0368167⟩, ⟨0x6f5f47c1c00da06b81f00f007283301700ad054821c0e2066030013009203a,61,0x47012c01200968131011003d002480e701020168035019e020601c403b0077016c067407180ba01700670099815b02b405380a60033017e00680778066004e002c0028008029005240a58140015c05c0052805e006c05a00b4819a01b4017c0a5005302dc031800d8000015805ac06b80d9⟩, ⟨0x37afa3e07803301900b805682a410e071033018009803a,47,0x4002c007a00a401fc092010c020c045c09d0125033e05900ac015602aa05e006300d701b403e4013800b000a00200b38066028a052408380d9028005b800d80000150017c0a5005e00a6048001b016802d206680c7017a⟩, ⟨0x37afb0b15003e01e00e003881a80d006703201800a0029,17,0xe100c4039406e006a00c202e805c00df031e039006a00d30294052c0b780dd⟩, ⟨0xdebebd05400f807803601980b8053028013208704001c40ce04c02480b4052018,22,0x6100a6006003b4055806b00c2009805980b8004e002c0028008029402b80b8001b0000029402f016b⟩, ⟨0x6e4f5359e611603e01ca0b80568280102071,8,0x2840258048809c01ee04fc0a00158⟩, ⟨0x37afaf4d0903e01e00e506603201700ad054821c0e20670300130092018,54,0x7a012d01e00170053002100d4030800701a200600088081807100ec02ac02800a101c601840130056016602e80d18155003205e00d080f9004e002c002800802ce01980a2814901b2015c057017000360000052805f029401780298036007005a0056016b⟩, ⟨0x1bd7d7a68f81e00e506603201700ad054821c0e20670300130092018,37,0x165024800c40628024003000d007b807a00ac005403a807f0204041809281a4004e002c00280080000059c0330145029205280838057014a01780298120006c00e00b40169⟩, ⟨0xd7a83e01e0071034019c0c0049,6,0x4f809e01de03d8052816d⟩, ⟨0x1bd7d1f03c01980c805c02b4152087038818009803a,32,0x24801e80b2801502a001fc0178106022e04e809301a601a405b40d281a0007000d80b4016900000514083814000ae02a002f0053024006680c7017a⟩, ⟨0x36cf9e60d404001f20f207403841820b805802b41520a4050021c080018,6,0xa7802f02b0045c04a8036⟩, ⟨0x37afaf5d4e68fc1f20f207803841700b005682a41480a004381c40d006702800e805a018,26,0x2580f200ce02e405b807800e806a0041809a00aa059c0330053029405a8043816d01d604ec08100520218049808380f9⟩, ⟨0x6b2753617007903c01980c605c02a414008e04001c40ce0640300124052005,14,0xba80c0026a005c03180b5013c059c03300a501a406980b5805e⟩, ⟨0xdeb83c01980c805c02b4152087038818009803a,48,0xfc00540b4007c03500238041809a035401a80d4810501f804300830126027600dc0d300db01a403ac0b6816b015802180d380390334048000000f9028a052808380d9027805000bd0057010a021c05680a8014a01780c70053⟩, ⟨0x37afa3e07803301900b8054821c0e20660300130074019,72,0xe0007c09a00ab01ea04d40248188024e00240b0015402a204840b1816200d604300980176027202b006b012502e602fc0b58190018c035c06d00f902ce01980a30147020e036409e014002f402140570087015a05b800d80a800be05280050149009404040c3805e028a008001d8168000e01a40d58169004e014c005800500100000052818e⟩, ⟨0x1bd7cf303e01e00cc05c02c01580a6047022010e0710338180098049014806401e00c,36,0x23801b804b804500ec027007b8029003e02cc0bc80ac023c006406100bf02d6064c0cc0101004e002c0028008015c05c000d805f02940028000003b0086029402f0149⟩, ⟨0x1bd7d1f03c01980c805c02a410e0710300130074019,77,0xfb015202080140029008c050408c004502580444015005400e4049c0ac815402a205940b0816302c404c007b80c5014e009403a8050009e0044007807f007a005403d01210244043009281ad008606b00100002030e001c01d806902d005a408080f900cc009c0058005001000000a28144029005240a50107027e05000bd0057010a02a0052805e031c014c09481ab⟩, ⟨0xdeb83c01980c805c02a410e0710300130074019,72,0x23a0460068804e0098046409c013401d8024807300f301e4020c05a00a000f202680550063026a0448067012702b204340af016002a805440b2816402c605880618130008604e809b8139024c066006d80d201d605b4060016b015802180d7000a01f403fc000016700cc05240a500d9027805000bd005702d4021c05680a500bc063802981ab⟩, ⟨0xdeb87381e00e1066032810e08003e01e40e206a03401980c804c02480e8070008,13,0xb6033a012407180810174002c00001490294052c05280d7⟩, ⟨0x6f5f3cc25c0e003e01e00e506602e010e07c03881980c004c02480e8052018,39,0x460047808b0118025c04e00f7036004cc0ad815a029c053001a8116017e016800d00d5004e002c0028008029202b80b8005f0294017801c80360070031800d8000015805ac06b80d9⟩, ⟨0x1bd7d1f03c01980c805c02a410e071033018009803a,39,0x1003d00bf0030049008a011701ac06c40b2015802f0031806b80f9004e002c0028008029203640a0017a015c006c02f018e025200d80b4001400d205a40298146000006ac01c81af⟩, ⟨0x6b23429a120d705c01e00aa054821c100071034019c0a0029,8,0xe001bc0718056016602e80b38066⟩, ⟨0xdebe9034240f807903c01d40cc06402e01580a904381c40ce0640300130092018,45,0x1500fa050803e008b012602300470097013803dc0d98127015805600aa815202d605e00d301a101f2009c00580050010059c03301450292015c0b8001b000005a8052805f029401780298129007200d801c0168⟩, ⟨0x37afb0bd7a6b1c54025c07c83c01d00e507002e013208703e01c40ce06002480b4052018,19,0x5805f807c0068026007b809b00aa032006a00d30000052809e0170014a017801c80dd⟩]
def os : List (Nat × Nat) := [(386,0x1af5d4e67983500f207803841900b805682a414808704081c4090018), (387,0x37afa3e07803941980c805c02b41520870388180098048), (388,0x1bd7d6489701f00f207803601a00cf06602dc14c0a0044021c0ec071037019c0c004e0260120052019), (389,0x6f5f593a3e07803941a00cf06602e01580a904381c40c00590270130090019), (390,0x6f5f6cbaf507c03c00ce05801800a4048019), (391,0x1a3e09402a414e08703400b4052019), (392,0x1b67d1f06a02580f907403941c20d806803301700b005602a414c08e04381c80e2060), (393,0x6d9f539a120a002c40e40710300120052019), (394,0xdebea6f47c0f007283301700ac054821c0e20600288130090019), (395,0x37afa3e07803941980c805c02a410e0710300130090019), (396,0xdebed97593a3e07e83e01e00d006782e01580a904c821c0ec06803381800ae018), (397,0x1bd7d4de8f81e00e506602e01580a904c821c0e20600288130090018), (398,0xdeb83c01980c805c02a410e071030013009003a), (399,0x1b0b15005c01f00f007001c40d0064030014005a029), (400,0x37afb0b07c03c00e20660320124052019), (401,0x6f5f727a9a07c03d01e00ec07083541700ad03881a00ce04f02480c0032008), (402,0x1bd7d7a68f81e00e506602e015a0a904381c40c004c02480b4040019), (403,0x6f5f6160f807001c40d40670300124052019), (404,0xdebeb233cc0f807803a41ca0d806b83541980b805682a410e0710300130092019), (405,0x37afaf4d2068481f00f007283301700ad054821c0e20600260124040019), (406,0x6c2f5342a00b803e41e00e807003601aa0b505682800e2064030014005e029), (407,0x6f5f5e80f007283301700ad054821c0e20600260124074019), (408,0x1bd7d7a83e01e00670280124052019), (409,0x37afaf5d1f06b01e00e505c02b41540a904381c4092019), (410,0x37ae0f007283301700ad054821c0e20600260124074019), (411,0xdebea6b47c2a013206d035c0f007283541700ad053026410e08003c81c40cc04f02480e805a029), (412,0x6e4f6cfa9acf307001f00f205c02b4102071), (413,0x6bd039c14807703841980ca04381e40d00500270130092008), (414,0x6f5f535a3e12c86d035c0f007283541700ad053026410e08003c81c40cc04f02480e805a029), (415,0x6f5f47c1c00da06b81f00f007283301700ad054821c0e2066030013009203a), (416,0x37afa3e07803301900b805682a410e071033018009803a), (417,0x37afb0b15003e01e00e003881a80d006703201800a0029), (418,0xdebebd05400f807803601980b8053028013208704001c40ce04c02480b4052018), (419,0x6e4f5359e611603e01ca0b80568280102071), (420,0x37afaf4d0903e01e00e506603201700ad054821c0e20670300130092018), (421,0x1bd7d7a68f81e00e506603201700ad054821c0e20670300130092018), (422,0xd7a83e01e0071034019c0c0049), (423,0x1bd7d1f03c01980c805c02b4152087038818009803a), (424,0x36cf9e60d404001f20f207403841820b805802b41520a4050021c080018), (425,0x37afaf5d4e68fc1f20f207803841700b005682a41480a004381c40d006702800e805a018), (426,0x6b2753617007903c01980c605c02a414008e04001c40ce0640300124052005), (427,0xdeb83c01980c805c02b4152087038818009803a), (428,0x37afa3e07803301900b8054821c0e20660300130074019), (429,0x1bd7cf303e01e00cc05c02c01580a6047022010e0710338180098049014806401e00c), (430,0x1bd7d1f03c01980c805c02a410e0710300130074019), (431,0xdeb83c01980c805c02a410e0710300130074019), (432,0xdeb87381e00e1066032810e08003e01e40e206a03401980c804c02480e8070008), (433,0x6f5f3cc25c0e003e01e00e506602e010e07c03881980c004c02480e8052018), (434,0x1bd7d1f03c01980c805c02a410e071033018009803a), (435,0x6b23429a120d705c01e00aa054821c100071034019c0a0029), (436,0xdebe9034240f807903c01d40cc06402e01580a904381c40ce0640300130092018), (437,0x37afb0bd7a6b1c54025c07c83c01d00e507002e013208703e01c40ce06002480b4052018)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 386 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x30197f4bf45f52f897a0b5a5ab2d51684aec5712b795b8aca5622b09560a6a53428410b882640f1940c8c6163031808bf05a628613d89b43f41e40e306e43681a70ce05b02a014b0a0850027a13609804b424412008d03fc1e409a04782380e606b03080fc05e02b else (if page<2 then 0x5e1af0577eb875c32e155f8ae35702b4159eacd55a2ac9552aa154b2a3d50ca805372861428a094e7a7253889ae4cea66132498e4c1a5f12c694b4a5252525e926490a46d224901464226512e89644a22090ea8734309fecfce7cc3ad9cd4e1666e3339850c24605 else 0x80ec02200effc7f9bf09f82fc07df3e79f34f977cb3e39ef2f767b2bc49e22f10754baa1d40e9273f399dcb6e5371f38f1c74e2970ab7c5baedc46e036e1b3ad956ca3629b10d876be35e9ae6d6f6b3b511a82d4069eb4d1a64d1664db2658acc5162130e9814bc4)) else (if page<5 then (if page<4 then 0x9bbcdd66e33709b34d566a334497c4bde5e32f0974cb9a5bb2db96d4b0257d2b89574aae54b2a49514a7e53d2868f547823bb1d78de467a3371968c445fe2fb1688acc54e29d0fd87e43ee1e50e586e435e1ad0c9864431e18709c84b41e20bf03c81940c604301e else 0xc37e1bb0d986bc326187065831c17e04701d80dbf95f26efd756ba85c6edf96fab7cdb82db76d4b695b3ed936a6b4d59bacb5657b04581ebbb5d1ae75706b735a0acd565aafd57baad52de93b46ea3651ae8914089f44f9e7c93cc9dc4ede76b3ae9d6cea6751386) else (if page<6 then 0xdfdefe37efbecdf5efa3783ba8dd3ee8b713b4dd89eb2758dab1d586abf55baacd556a93547aa1d45ea2b4f9a7bd3d69e34efa62d29694749fa4dd13e86740ba04d0167ab3bd9ddceae74b39f9bbcdd66e73719b7cd1e63f26f924c8263c31c78d0c5c625b127873 else 0x3801bfc))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6839 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6839 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6839 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6839 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6839 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 49, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6839 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 369) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg369 : ∀ k : Fin 2, 6839 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 6889 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (369+k.val)-6839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 371) : 6839 ≤ seedRef (i) ∧ seedRef (i) < 6889 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6839) := by
  have h := origin1Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6839 ≤ i) (hi : i < 6889) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-6839) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6839+(i-6839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-6839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg371 : ∀ k : Fin 1, 6889 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 6957 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (371+k.val)-6889) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 372) : 6889 ≤ seedRef (i) ∧ seedRef (i) < 6957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6889) := by
  have h := origin2Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6889 ≤ i) (hi : i < 6957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6889) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6889+(i-6889)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6889) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg372 : ∀ k : Fin 1, 6957 ≤ seedRef (372+k.val) ∧ seedRef (372+k.val) < 7007 ∧ seedMask (372+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (372+k.val)-6957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 372 ≤ i) (hi : i < 373) : 6957 ≤ seedRef (i) ∧ seedRef (i) < 7007 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6957) := by
  have h := origin3Pg372 ⟨i-372,by omega⟩
  rw [show 372+(i-372)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6957 ≤ i) (hi : i < 7007) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6957+(i-6957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg373 : ∀ k : Fin 1, 7007 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 7060 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (373+k.val)-7007) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 374) : 7007 ≤ seedRef (i) ∧ seedRef (i) < 7060 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-7007) := by
  have h := origin4Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7007 ≤ i) (hi : i < 7060) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-7007) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 7007+(i-7007)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-7007) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg374 : ∀ k : Fin 4, 7060 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 7110 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (374+k.val)-7060) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 378) : 7060 ≤ seedRef (i) ∧ seedRef (i) < 7110 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-7060) := by
  have h := origin5Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 7060 ≤ i) (hi : i < 7110) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-7060) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 7060+(i-7060)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-7060) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg378 : ∀ k : Fin 8, 7110 ≤ seedRef (378+k.val) ∧ seedRef (378+k.val) < 7169 ∧ seedMask (378+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (378+k.val)-7110) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 378 ≤ i) (hi : i < 386) : 7110 ≤ seedRef (i) ∧ seedRef (i) < 7169 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-7110) := by
  have h := origin6Pg378 ⟨i-378,by omega⟩
  rw [show 378+(i-378)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7110 ≤ i) (hi : i < 7169) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-7110) := by
  simpa only [show 7110+(i-7110)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-7110) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7169, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs372 : i < 372
  · by_cases hs369 : i < 369
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs371 : i < 371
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
  · by_cases hs374 : i < 374
    · by_cases hs373 : i < 373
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
    · by_cases hs378 : i < 378
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<52) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<52) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7]
  by_cases h : i<7169
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7169 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7169) hj
    change Sat f (wantedMask (i-7169))
    rw [q]
    exact outGood f good _ hj
