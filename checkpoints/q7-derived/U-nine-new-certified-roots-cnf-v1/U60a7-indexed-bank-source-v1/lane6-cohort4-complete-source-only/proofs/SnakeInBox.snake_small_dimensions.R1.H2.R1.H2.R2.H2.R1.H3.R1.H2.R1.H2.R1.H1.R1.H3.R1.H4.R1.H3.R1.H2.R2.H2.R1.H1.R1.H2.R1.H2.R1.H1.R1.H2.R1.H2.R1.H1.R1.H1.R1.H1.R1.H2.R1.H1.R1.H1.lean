import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x11802c015c06e0350100064028008, 0x8c02600b00380100064028008, 0x8c02600b0038010006402c008, 0x337411804c02180f205701c0080032008, 0x12803c819c06a0300148098048008, 0x1a9a0e004a02000ff06082e014009d04c81a008003801800b4052008, 0x1a9acc6892438012808003f41820b8054828013206802000e8052008, 0x6f5f5359ba10e04001fc0f806082e013208804302000d006002080e005a008, 0x679823009803c8154070008, 0x198e0248048014009, 0x6a68052009, 0x6a68130009, 0x1bd7d63684b37598d08003fc1e20e406403041700a304081f40e0040016008002400a, 0x353400b, 0x4b015806c01e00b405400c, 0x11a00d, 0x3534013, 0x46013007903080a4032014, 0x1a8074032015, 0x12a015, 0x12e017, 0xd4d66eb31a10007e83841b00d005c026411006002080f405a018, 0x45a10007f83841b00d005c028013209204502200c0018, 0xcc02e014009904b0250110018, 0x6798130018, 0x6a68130018, 0x492018, 0xcdd0218042019, 0xbc02000f20760340160052019, 0x3c80e406a019, 0x5e00f2076034015406a019, 0x5e0100079034015406a019, 0x3c8104072019, 0x19ba12e04601300860300160080019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x6c826412e019, 0x920132019, 0x1a9acdd00e803c01c, 0xcdd663413801c, 0x2080f405a01d, 0x13e01f, 0xa0030010007d02080d4052020, 0x6d9f37598d0a0030010007202080e005a020, 0x1a9ad1f66e82800c0051826410007d02080e0068020, 0x50010004101f00f0070020, 0x1a9acdd66342800d705c028c10007f02080f0070020, 0x50018007d02080f8070020, 0x6a6b3cd9bacc6892028010007f83841b00cd06483041700ad054828c10007d0300104070020, 0x6a682800c004000f8078020, 0x25c124050018008003e8180082020, 0x1a9a0a004001fc0fd07c03c41cc0c906082e01520a304001e4082020, 0x35359ba12405001800b604302000fa020, 0xd4d0104074021, 0xd4d0300074021, 0x2900790328154092021, 0x67983500b804c8218050022, 0xd0906b818209c047021805c022, 0x3534023, 0x1a80b4052025, 0x6f5c0ec06e034019c08c026, 0x3380dc052027, 0x35340c105f819c052027, 0x6a01700a90530290110028, 0x33cc1a805c028c132028, 0x4b2028, 0xc405a029, 0x6f5c0fa079032811005a029, 0x35340c105f82f4062029, 0x3c80e406a029, 0xbc02000f206802c015406a029, 0x5e00fe079032816006a029, 0x3c80e406e029, 0xdeb81b80d006702b811806e029, 0x1a9ad1f06d83680ff06002e01460990300104072029, 0x3c8104072029, 0xbc02000f207603a01a0082029, 0x361617007802a414608003e81c409e029, 0x25c0bc038010007903b01d00d0029, 0x960152029, 0x3780fc05e02b, 0x68482000fd07083601a00cd06082e015a0a30500248114088030010407a02c, 0x1a9acdd04602000ff0708340170098043018008002c, 0x1a9acdd05001fe0f806002e010c080030012408202c, 0x1a9acdd05002000fe07c03841b00d006082e0132088043018008202c, 0x3580fd06e82b414602c, 0xcdd096014602c, 0x6a6815802c, 0x4ba02c, 0x2080f406a02d, 0x3e810407a02d, 0x6d9c2e00f004001a009a02d, 0xd8583f41e00a303c81a00a002d, 0x3e81c40da02d, 0xd4d06b81fe0ee06082a814c02e, 0x3881bc0ce02f, 0xb803c0100071034019409a030, 0x2580b803c010007d03881a00a0030, 0x82031, 0xa800e2031, 0x11883041700b50518278128034, 0x6d01e80b805a828c128034, 0x68f83680bc05c028c128034, 0x22106082d41640ad0548270130034, 0x4420f805e02e016a0b0056828c130034, 0x1a3e0da02f01700b20520274132034, 0x6a683680f405e02e0146034, 0xd1f08841f80f805e02e0146034, 0xda03d01780b805a82c8148034, 0xd4d6900168034, 0xbc02000f20760388194070035, 0x3c81d40aa035, 0x66e823009804301e40b0035, 0x66e823009804301e40c2035, 0xd4d690016c036, 0xd85828c1000790340160070037, 0x3c81dc0ae037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x6a682800c00388184078038, 0x1bd7db383c00f207103401600a0038, 0x5e00f207603a01a00b0038, 0x5e00fe07903a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e00fa07903b01c40ca038, 0xd1f06d014609d04c810407a039, 0x6081e4082039, 0x1a9a0e004001fa0a904e826408003a, 0x353410005e02e016e0a304f826408003a, 0x6a6b37603a, 0x6a6b47e03a, 0x36ce03b, 0x1f40da03d, 0x17a03d, 0x684b3741ae05181fc08203f, 0x35359bacc688741fe0b8051826408203f, 0x1a9a10e83f81f00e605c028c08203f, 0x17e03f, 0x1a9acdd08842300f807002f017009804301e40b0040, 0x33cc10007f83841b00d006082e014009c04902280c0040, 0x2480e004001fa0c105c02800c0040, 0x6a6b3cc2480e004001fe0c105c02800c0040, 0x4900fd06082f40c0040, 0x67984601c008003c81d40c105c02b4140040, 0xe004001fa0c105c02b4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x19e60d483f01e20c105c02b4146040, 0xd4d679838010007f82e015a040, 0x4900fd070030417a040, 0x6a68180040, 0x15005c00fe071034019c0a0041, 0x6a6b37414008083fc1f00f006c030017009904402180c0041, 0x36160e607202040f2041, 0x924182041, 0x960182041, 0x974182041, 0x328154092045, 0x33815c092047, 0x1ac80708344098048, 0x6a68190048, 0x1c40a2049, 0x3c81840b2049, 0x1ac8067033009c04c, 0x4001d80e106e036019a0c405002300c004c, 0x2000ec070836019a0c405002740c004c, 0xe603f41d80e1066832811804c, 0x6b1819804c, 0xdb385c01e008003881a00ce04d, 0x5c01e008003e81c40d004d, 0x6bd01c20df06a01580a804e, 0x6b1819c04e, 0x1c40a204f, 0xdb389602e00f003c81c80d004f, 0x5c01e008003f81c40d804f, 0x5c01e008003881b00d0050, 0x36ce0f004001b80d0050, 0x1c40c2051, 0x1ac806703300e2051, 0x35e80e106c82640ac054, 0x35e80e106c83240ac054, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x3f81e40ee057, 0x600218100058, 0x1b2059, 0x11687c03d810007f83c41c80e106c02b014009d04902280e0060, 0x10007f03c81e20ea07203841920b805482981480a004c8248114060, 0x4001fe0f107203841b00c905c02a414c0a40500248114060, 0x22d08003841b80d80680248114060, 0x4001fa0f407603841b80d806802f0140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x1b6711684001c20d806a8340146060, 0x19bacc687802000fd070836019e060, 0x1b0b07303901c0060, 0x1b6715005c01e407203881b00d0061, 0xa802e007903881b80d0061, 0x6c2c1e00a303f81e40d8061, 0x36160e607202040f2061, 0x9601c2061, 0xd85828c0cc064, 0x1d40da065, 0x3f81c40de067, 0x3f81e40ee067, 0x5c01e008003881b80d8068, 0x35340f806403041700a904402180f2069, 0x1b0b12e028c0f2069, 0x1da06d, 0x1fc0ee06f, 0x2040fe06f, 0x1de06f, 0x1b0b07803981c8070, 0x542070, 0x1b0b05182040f2071, 0xfa073, 0x2040fa075, 0x1ea075, 0x2040fe077, 0x1ee077, 0x1f2079, 0x1b0b07303900fc07c, 0xd8583f414607e, 0x1fe07f, 0xcc60248114086, 0x32c0d605b027812e086, 0x21d06f03601ae0d20630278130086, 0x6a68144086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x8a41a00b00500238118088, 0x8a41f00f007303901900b805802a4146088, 0x2a4132089, 0x324152089, 0x353408b, 0x11483b01780b005702b414808c, 0x11e08d, 0x27412a08d, 0x2b413a08d, 0x67832c18e08f, 0x3534093, 0x37413a095, 0x6d81ec0b805b82c814c096, 0x492098, 0x6d81fe0b805b828c13e099, 0x36c0c105b828c13e099, 0x1f60db03f81f00be05c02dc146099, 0x708364192099, 0x7083641ae099, 0x679813c09c, 0x4b81ac06082b414609d, 0x6d01fa0d505c02d414609d, 0x6082f415a09d, 0x7e830417a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0x7f830417e09f, 0x37c17e09f, 0x7002000c105f02f01700a0, 0xd4d03041460a1, 0x6a681c20a1, 0x14a0a3, 0x14e0a3, 0x2a007e83c41d80c906082e01520a3, 0xf406a01f00e106882e01520a3, 0x1560a3, 0x9703580fd078830415a0a3, 0x1660a3, 0x1e60a3, 0x35ea0a3, 0x6d9b6160a3, 0x6a01e20c905c02a414c0a4, 0x6d81ec0be05c02dc1640a6, 0x3d80fc07803b41c80ac, 0x4ba0ac, 0x6082f416a0ad, 0x7e830417a0ad, 0x6082fc16e0af, 0x1820b1, 0x7e830417a0b5, 0x19bacc6892438010007e83041700b7, 0x7f830417e0b7, 0x3f41ba0bd, 0x3f41da0bd, 0x3fc1be0bf, 0x1b6708083c81c20c1, 0x1b6708083c81e20c1, 0x6a83341920c5, 0x3841a20cd, 0x7083741aa0cd, 0x7e83841ba0cd, 0x3841a20cf, 0x3c41c20d1, 0x7481a80d3, 0x7e83841ba0d5, 0x3ec0fe07c03dc1cc0d6, 0x1b6708083c81e20e1, 0xdeb6c2c1cc0e4, 0x3f41ea0ed, 0x5420f0, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae141, 0x37ae149, 0x37ae171, 0x37ae179, 0x43a197, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4521af, 0x4581af, 0x4381b5, 0x4421b5, 0x4581b5, 0x43a1b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4421cd, 0x4421d3, 0x4381e1, 0x4401e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4521e9, 0x4421ed, 0x4581ed, 0x4521f1, 0x43a1f7, 0x9744b2249, 0xa804b8258, 0x542259, 0x353598f, 0x34259e7, 0x347da13, 0x3535a41, 0x35e9ac9, 0x3535a3e0a004001fe0f807083601ae0d005c028c10007d0300104070020, 0x35359e608003fc1c20d806803041700990440180080018, 0xd4d679b37410007f03f41c20d806802e01320880430180080018, 0x6f5f5340f004302000f207102480e8052019, 0xbc01fc0f207102b80e0052019, 0xd8502e0152086, 0x6a682000fd07083601820b8051818008002c, 0x1b0bd4d0a802e010007e83841820b805182000e2061, 0x25006803280dc06002f01680a4032008, 0x3617a9a0b803c01c20d105181fc0e2041, 0x1a9a05c02a410c078, 0x1bd7d85828c1000790308124070029, 0x1b0b05181e40e2069, 0x4001fe0f207883a81c20c906082e01520a605202800e0040, 0x6a681fe0c105c02a410c061, 0x35340ff06803041700a904c8218100041, 0x6a682000ff07883901c20b805482981480a003c81800b2019, 0x1a9a07f83c41820b80548218100041, 0x35359e608003fc1e20e407083041700a9053029014009903c81800b2040, 0x36cfa9a08003fc1820b805181e4072029, 0x6c2f53417808003fc1820b805182641000790340160080038, 0x1b67d4d04001fe0f106082e013208603c8180080039, 0x1a9a07f83c41820b8054826410c080]
def ts : List Step := [⟨0xd4d03fc1e20c105c02a410c080,36,0x2340464036806f004201c80a681750120006407d017b02ec058c086010d026a04c0042016102c4021404300e202de04d00850124019205cc07580ea02260454074816a⟩, ⟨0x33cc1e00cc06582000ff07083581a00c105f82e014009904402180c0018,8,0x2e03e00738100018c041c0918120⟩, ⟨0xd85ea681fe0f10640304170099044021810207903b8180052018,53,0x450018028001c80bb016c033c03b007700e8045c0be813d02ac052809e0150029803fc048016600340034008016301cc03dc078810d0224045009c8130010805840b10085010c038c072810a0248044c08a812b0192027007580ea01b803a405180e1⟩, ⟨0x6a6b3cc1c009404001fe0c105c028013206802000e0052008,8,0x2000014083804600b2025404a0097⟩, ⟨0x19e612e08b43e01ec0d604001fe0f107203841b00c105c028c14009204501c00c0040,4,0x20202fc047012b⟩, ⟨0x1a9a07f83c41820b8054826410c029,74,0x22800c014002ec05b00cf00ec01dc03a00f9004c03fc0c0014a02b605640a201500298053c0a6817f02ba009c00d817e00a2058c07300f701e2044808a013601080024051800d00200580070807b02f405dc0b08162010a021809d813001a803bc0b900dc0138049008a80c902e60428089810d021803a407600e201bc05f007180e502d403ac075016f⟩, ⟨0xd4d03fc1e20c105c02a4132086,22,0x8c809602bc00e80218181007805840b10085010c045409a009c01d603a806d80dc02f805bc0b500e9⟩, ⟨0x6a681fe0f106082e0152086,39,0x1a4081806d00de0464039014d004205d4048001901f4060804e017c02c604300868112026a04c0042016102c4021404300e202de04d00850124019205cc07580ea02260454074816a⟩, ⟨0x1ac8070834409c04c,3,0x298093812a⟩, ⟨0x6a681fe0c105c02a410c041,74,0x29000e0076034c01780f3001e02a002f805c014e046002c815a028c04980190128018e02a805c00bb02ca02dc05181680006002000c81740308013c0050043006e020404e809e0078039807b80f102c8045009a8137027002100b08162010a02180710134021404900648173022604540560171027404c006e016f01d203680c180e301ca05a807580ea⟩, ⟨0x6c2f5341780b804a01fe0f007083041700a905182640fa0790388180080029,29,0xad018a009001180c702ac05980a800be030805fc0bc804f02f000280b2011402c205880428086021404900898115015805c406e00ef⟩, ⟨0x6a681fe0c105c02a4132086,36,0x124053808c81430280057801d0043030c00f00760136027404ec098016102c40214043016f01c603940850124019205cc089811501d204c806d018301d605a80750185⟩, ⟨0x35340ff06082e0152086,67,0x45c090007401c205b403f8178019e010403080f000c0028c06c80a401a602c802f8054021e05280ac0145028205300a780900016006407d0187030a05c403280dc01b404c80c18124019205cc0850163021804340880112022604d809a813a027604c0042016102c40214043011501d203880b780e301ca05a807580ea⟩, ⟨0x6a681fe0f105c02a410c061,42,0x400100006600c407d808a0294052009f013f006c045800c001a0146009405280e601ee03c4086010d027004c0042016102c4021407180e50070021808a80e9017a027004c80eb02d405bc0750188⟩, ⟨0x35340ff07882e0152086,47,0x130021002d029605240a10055002c03bc0518018018205d4095812f021603240c480e601ee03c4086010d022604e0098008402c2058804280e201ba038c0728038010c045407480be017a027004c80eb02d405bc0750188⟩, ⟨0x1b67d4d05c02800f2078030010007d03c81c40d0061,11,0x13403c8043010e018c06500b401ba019004c8132⟩, ⟨0xd4d68fb374140060028c13208003e81e4052020,4,0x5c00b00268099⟩, ⟨0x35340ff05c02a4132086,50,0x100016030800b40a100b000b000e8021818c013603bc01e00e601ee03c40b20114010805840b1008501c4037401c0086017c02f4056010b0192062c0b880da0314027004c818801c603940b7813a027004c008a811301d205a807580ea⟩, ⟨0x1a9a07f82e0152086,33,0x2d00b4008001a001901f406340c5817101b4062804e00380132062006e80e301ca039807b80f1022604e009d013001d603a80420086022a03a40b5016f⟩, ⟨0x1bd7d4d66e82000fe07e83e01c20d8068030417009904402181000680300104070020,16,0x11600bc003801500ac03a407580e601ee03c409c000a00860278013809d⟩, ⟨0xd4d03c41820b8054826410c041,40,0x17402d806780bc01a401f803e80be031e03bc08a013b0108039006a809f025603240b800a3006a038809c0133031c04940898037010c0454021809e013802040b7813001d205a807580ea⟩, ⟨0x6a681e20c105c02a410c041,49,0x14a028e03e403380140026038406f807400de0008000807e00fa01d40390022003206400518035024a058c0868112026a04e009d813001080388099818e0226027007580ea010200dc043011501aa027c0b500e902de0028021809e⟩, ⟨0x36162a00bc05c01e00a304001fc0f20710340184082029,8,0x1a0013806780d70134032c05a00cc⟩, ⟨0x6a681820b8054826410c041,37,0xa4014601e807f00be031e03bc04200e2010200dc043012402dc03240c900d5013e010c0af809e013805bc09d80e40266063808a811301b4064409d013001d603a8074816a⟩, ⟨0xdb3ebd02e010007e83d01e00e106c03401980bc05002000fe071034019c0c0054,8,0x25a030c05c80d60154034c05580d1⟩, ⟨0x1b0bd4d66342f017007e83c01c20d806603041700ad051826010007903b01c40a8041,35,0x3200aa00a600d401bc058807000c40340067819401be01380b181640228021004300e2023a042803200810324035404f804302be02780920113022a05b8072011b⟩, ⟨0x3617a9acc685e02e014007e83c01c20d806082fc1700a304c0220100079038815008202c,46,0xaa80f201ea032008000b501ac047008300b301a601d006b8078032a014c017808c01e203dc0b1810c02c80450042016102c4021408e810a010200dc043019201aa027c021815f013c0490089811502dc039008d8059⟩, ⟨0x1b0bd4d66342f01700a003f41e00e106c03041700a304c0220100079038815008202c,23,0x15c061014402a0053408481960236016407880f70214064806a809f0086057c04f0124022604540b700e4⟩, ⟨0x36cfa9acc685002000e106c03401700a304001fc0c005602a0104078038,12,0x28c031c04480b8005e00c008a008402c4021401b8086⟩, ⟨0x35340c105c02a410c041,89,0xa901ec03a005700aa01da02b409600b9017004c407a010200dc01980a901510292055c0a9815502a803080620105005601bc014802800b600a80440198015e017802e8197016e03c005181680006002000c819302dc0490064819201b4064400500d50086057c01b8081013e027804e016301cc03dc078810c0224045009a8138027404ec09800eb01d402100b08162010a02180b780e40266063808a811302d4047408500e9⟩, ⟨0x1bd7d85ea683500f105c02a414609904001e40c2038,11,0x5c00518042022c0430086816102c402140430115⟩, ⟨0x1bd7d85ea6b31a0fd07883801820b8054828c13208003c8184080038,20,0x1aa01d403a0025023e006804c01190128024c0a701400334058c0420086021404940898115⟩, ⟨0x6a682000c105e02e014609903c8100074039,19,0x20c080007400d601280238042028205200a7814d0128058c086011202c20588042810a⟩, ⟨0xdebec2f53598d07e83c41c00c105c02a414609904001e40c2040,12,0x3a01bc00d011e013006700cd8163010c04940898115⟩, ⟨0x1bd7d85ea685400fd07883041700a905182641000790308100070029,12,0x2440250087014e014605000b8019a021404940898115⟩, ⟨0x6f5f617a9acc683f41e20c105c02a414609904001e40c2040,14,0x37811e008e06700cf004302be03380ce8163010c04940898115⟩, ⟨0xd4d03c41820b80548218100061,37,0x110086004c0670068011a05200a68094023c01bc01280730032067c0b180e601ee03c409a813001d603a80428084010c03880b78133031c04280cc812502260454074816a⟩, ⟨0x6a6b3cd9ba0bc04001fc0fd07083401820b804c822010c08003f81e40d006002000e0052018,17,0x48016c01b005e00df029001f803e814d017c024404781670034045008500e9⟩, ⟨0x353410006803041700a904c82181000680300124070029,50,0x3581040092040006780fc0294052006900740298053400e0075000c008801381a102c6039807b80f10218044809b013b026002100b08162010a02180b780e40266063808a8113021403a40cc80c902d403ac07500ef001200340080160⟩, ⟨0x35341a908003f41c20d006082e01520a004c818008003a,14,0x8400c6020004840410095012805380ab0140028405840b10085⟩, ⟨0xd4d03c41820b8054826410c080,37,0x6f023c011c0ce01a20084068c06a00a3018003bc07880f702c603b0086010d02c20588042808601c405bc099818e021406640928113022a03a409580c9034005a807580ea⟩, ⟨0x6a681e20c105c02a410c080,38,0x35011900de00840390022014604580a0814f029a0244047801901f406900d001630218043409a813001d603a8042008601c405bc099818e023a04280cc812502260454074816a⟩, ⟨0xd85ea682000fe068030417009904402180f207603701a00c004902000e0052018,46,0x8b80740080012c01f00a1016c033c038804900d804b806f815c0294052003e014c029a03fc05f0091011e059c00d0163021a044808a013b026002100b08162010a021807100e402660454089810a01d2032407580ea⟩, ⟨0xd4d679b37598d0f006d82f011808003f41c20d006082f414609903c81d80d006002c0080032008,16,0x1d005b001201f80078014810000de0310082011e0242058c08a010a⟩, ⟨0xd4d03c41820b8054826410c038,73,0x7401fa00fc0200004019e00f4024806c034e011002c811102ac05700a501480288037c0a8014c029a01f00ae80060044009c00d81a602c6039809b0135027604c0042016102c4021406c00e001c8035007100a3018003b007b80f100a2002802080ef021a068c09580c9019a0694075016f01d604940cc810a026606380898086022a05a808600e9⟩, ⟨0x6a681e20c105c02a4132086,28,0xde0478023819c035001040d180ef02c604300868086026606380850199024a044c08a80e90256032406681a502de05a807580ea⟩, ⟨0x35340f106082e0152086,39,0x1a808c806f004201c801100a3022c05040a7814d0122023c00c80fa035203340d2812502c604300868135026003ac0750084010c03880b78133031c04540b50113023a04280748199⟩, ⟨0xd85ea682f017007e83c01820b805181e40e2061,22,0xb6012400a0034002180cf00b0016806b80d100bc032c05a00cc02260210043011501c804c806e0171⟩, ⟨0x1a9a06082f41700a904c8218070029,47,0x30805b00a2003e01740a8016902d001bc02c80060034047808d81210122058c07300f701e2059008a0086026c0390085019901b805c409200c9035603680d50133031c05bc09d813a026003ac0750113022a03a40b5000a⟩, ⟨0x6c2f53598d0e083f41e00e607203041700a905182640f2040,33,0xb50252017806100c802d603f8087815601dc05600a08150029e03c407b81640228021004300e2023a05c409200c90356036809d813a0260044c08a80ef⟩]
def os : List (Nat × Nat) := [(380,0xd4d03fc1e20c105c02a410c080), (381,0x33cc1e00cc06582000ff07083581a00c105f82e014009904402180c0018), (382,0xd85ea681fe0f10640304170099044021810207903b8180052018), (383,0x6a6b3cc1c009404001fe0c105c028013206802000e0052008), (384,0x19e612e08b43e01ec0d604001fe0f107203841b00c105c028c14009204501c00c0040), (385,0x1a9a07f83c41820b8054826410c029), (386,0xd4d03fc1e20c105c02a4132086), (387,0x6a681fe0f106082e0152086), (388,0x1ac8070834409c04c), (389,0x6a681fe0c105c02a410c041), (390,0x6c2f5341780b804a01fe0f007083041700a905182640fa0790388180080029), (391,0x6a681fe0c105c02a4132086), (392,0x35340ff06082e0152086), (393,0x6a681fe0f105c02a410c061), (394,0x35340ff07882e0152086), (395,0x1b67d4d05c02800f2078030010007d03c81c40d0061), (396,0xd4d68fb374140060028c13208003e81e4052020), (397,0x35340ff05c02a4132086), (398,0x1a9a07f82e0152086), (399,0x1bd7d4d66e82000fe07e83e01c20d8068030417009904402181000680300104070020), (400,0xd4d03c41820b8054826410c041), (401,0x6a681e20c105c02a410c041), (402,0x36162a00bc05c01e00a304001fc0f20710340184082029), (403,0x6a681820b8054826410c041), (404,0xdb3ebd02e010007e83d01e00e106c03401980bc05002000fe071034019c0c0054), (405,0x1b0bd4d66342f017007e83c01c20d806603041700ad051826010007903b01c40a8041), (406,0x3617a9acc685e02e014007e83c01c20d806082fc1700a304c0220100079038815008202c), (407,0x1b0bd4d66342f01700a003f41e00e106c03041700a304c0220100079038815008202c), (408,0x36cfa9acc685002000e106c03401700a304001fc0c005602a0104078038), (409,0x35340c105c02a410c041), (410,0x1bd7d85ea683500f105c02a414609904001e40c2038), (411,0x1bd7d85ea6b31a0fd07883801820b8054828c13208003c8184080038), (412,0x6a682000c105e02e014609903c8100074039), (413,0xdebec2f53598d07e83c41c00c105c02a414609904001e40c2040), (414,0x1bd7d85ea685400fd07883041700a905182641000790308100070029), (415,0x6f5f617a9acc683f41e20c105c02a414609904001e40c2040), (416,0xd4d03c41820b80548218100061), (417,0x6a6b3cd9ba0bc04001fc0fd07083401820b804c822010c08003f81e40d006002000e0052018), (418,0x353410006803041700a904c82181000680300124070029), (419,0x35341a908003f41c20d006082e01520a004c818008003a), (420,0xd4d03c41820b8054826410c080), (421,0x6a681e20c105c02a410c080), (422,0xd85ea682000fe068030417009904402180f207603701a00c004902000e0052018), (423,0xd4d679b37598d0f006d82f011808003f41c20d006082f414609903c81d80d006002c0080032008), (424,0xd4d03c41820b8054826410c038), (425,0x6a681e20c105c02a4132086), (426,0x35340f106082e0152086), (427,0xd85ea682f017007e83c01820b805181e40e2061), (428,0x1a9a06082f41700a904c8218070029), (429,0x6c2f53598d0e083f41e00e607203041700a905182640f2040)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 380 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3ec1f4cf3c77239e9cc4e447113851bf8dbc6dd36c9b28d8a6c035e1ac8d4c69a34898e0c4c60f306981cbe05eb2f4976cb985b12ce166cb2e5892b194c8a4e526282130893e489227108c7d23e21b70ce060a2ed1708b4457e28a1428a084ea262127090446422c else (if page<2 then 0x5c22e016feb7e5beadcd6c6b505a72d3167ab3a58b2c55622b0557e2bd15e0aef5702b695aeabd55e2ae5506a7b53ba9bd4b2a424f1a7513949b14cba61d3089744b8a5352969434a024b1248900476232d14289d447222d110885441a1f10d685742a20f105c7e3 else 0x8113fbdfa8fc97df3eddf52fa27ce3e65efaf667a73d29e50f2678c3c51da4eba75b3a7dcf6e4271fb8ddbe8de66eeb72db6cd946bc35ddaecd566963491a34d16688341da00cfe67ab3d1992cc6662b2fd96acad653b291942c96648b201824c115d9aec9722b8c)) else (if page<4 then 0xaacd552a61521a9054769b34bda4751d285f428a13d08682b3f99fa4f1e7532f797b4bd65c12d29684b0e5552a694d4a564e126f936c9b24bb237919c89a33d19c8cdc6522d51698a9454229112387f438a17d0aa854c29a129091840c1fe0fb07b837412208b043 else (if page<5 then 0xcc9e64b30b97bcb7656b2058efc5de2bb137888c3c61cb0dd834c12e006ff77eebf3df62f9f7ccbe4ddbaeb5754ba35cf6e79703b7edbc2da76c2b57da9ed476a2b1bd81ec09603affd7cebe15ebaf4d796bbd5ddae4d6beb4b59aacc5652b0557aabb55d2ae7561 else 0xdcc6e5f72db95dc9ee4b723b90dc7ee2b711b81dbfedf76cbb5fda1ecb3623ad6d5aeaaf501a6cd33e9974c7a5dd29e94749ba39d186897445a1ed0d6867431a16d0ae7d33d19cdce6672f3959c9cdd66db3699b1cd866a334f99fccbe65b32b994))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6777 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6777 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6777 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6777 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6777 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 37, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6777 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 357) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.u60Bank68813) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg357 : ∀ k : Fin 2, 6777 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6830 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (357+k.val)-6777) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 359) : 6777 ≤ seedRef (i) ∧ seedRef (i) < 6830 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6777) := by
  have h := origin1Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6777 ≤ i) (hi : i < 6830) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh1) (i-6777) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 6777+(i-6777)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25FreshAt1 (i-6777) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg359 : ∀ k : Fin 2, 6830 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 6881 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (359+k.val)-6830) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 361) : 6830 ≤ seedRef (i) ∧ seedRef (i) < 6881 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6830) := by
  have h := origin2Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6830 ≤ i) (hi : i < 6881) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh2) (i-6830) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6830+(i-6830)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25FreshAt2 (i-6830) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg361 : ∀ k : Fin 1, 6881 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 6944 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (361+k.val)-6881) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 362) : 6881 ≤ seedRef (i) ∧ seedRef (i) < 6944 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6881) := by
  have h := origin3Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6881 ≤ i) (hi : i < 6944) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh3) (i-6881) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6881+(i-6881)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25FreshAt3 (i-6881) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg362 : ∀ k : Fin 2, 6944 ≤ seedRef (362+k.val) ∧ seedRef (362+k.val) < 6999 ∧ seedMask (362+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (362+k.val)-6944) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 362 ≤ i) (hi : i < 364) : 6944 ≤ seedRef (i) ∧ seedRef (i) < 6999 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6944) := by
  have h := origin4Pg362 ⟨i-362,by omega⟩
  rw [show 362+(i-362)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6944 ≤ i) (hi : i < 6999) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh4) (i-6944) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6944+(i-6944)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25FreshAt4 (i-6944) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg364 : ∀ k : Fin 16, 6999 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 7065 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (364+k.val)-6999) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 380) : 6999 ≤ seedRef (i) ∧ seedRef (i) < 7065 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6999) := by
  have h := origin5Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6999 ≤ i) (hi : i < 7065) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh5) (i-6999) := by
  simpa only [show 6999+(i-6999)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25FreshAt5 (i-6999) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7065, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs361 : i < 361
  · by_cases hs357 : i < 357
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs359 : i < 359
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
  · by_cases hs362 : i < 362
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs364 : i < 364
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
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u25State6]
  by_cases h : i<7065
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7065 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7065) hj
    change Sat f (wantedMask (i-7065))
    rw [q]
    exact outGood f good _ hj
