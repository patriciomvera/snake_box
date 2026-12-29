import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x49802800c004, 0x10e004, 0x2a806402a005, 0x1680a404a005, 0x1a80b404a005, 0xad810c006, 0x1780a404e007, 0x3380a404e007, 0x8c02600b003800c8058028008, 0x8c02600b0038010006402c008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0xae811400a, 0xa603300d805c028013409400c, 0x5680b404a00d, 0x9702b80dc03001780a804c00e, 0xb08124012, 0xaa03500e805c02c01540a4014, 0x492018, 0x3c80e4052019, 0xb3013801c, 0xb3813c01e, 0xb48144022, 0x9402a00d003801800a404c024, 0x1a80b4052025, 0x5681b405a025, 0x3380bc052027, 0x3380dc052027, 0xb60150028, 0x3c80e406a029, 0x3c80e406e029, 0x3c8104072029, 0xd503a81740ae055828811402a, 0x5681b405a02b, 0x4ba02c, 0x3881b409a02d, 0xd703b817c0b0057829811c02e, 0x4be02e, 0x3881bc0ce02f, 0xa0030010004101f00f0070030, 0xb803c00e206e03601a00a0030, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0xb803c010007103701b00d0030, 0x4ca034, 0xdc03e01720b605a02a0130038, 0x4081e40b2039, 0x4081e40ea039, 0xba817403a, 0xe004001820bc05c02c0140040, 0xe004001820be05e02c0140040, 0xe004001820be05e02e0160040, 0x4081e40e2041, 0xbc8184042, 0xe403601a00c90630310110048, 0xe503a81b40ce065830811404a, 0xe603b01b80d0066831011804c, 0x4fa04c, 0xbf819c04e, 0x4fe04e, 0x3881bc0ce04f, 0xc101a8054, 0xee03f01ba0da06a033013805c, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0xc581cc066, 0xc681d406a, 0xc881e4072, 0x4f826412e087, 0x5b827c12e087, 0xd603b01780b005682a814808c, 0xe603b01b80d0066832818808c, 0x492098, 0x708364192099, 0x70837419a09d, 0x7f82fc15e09f, 0x7f830417e09f, 0x7f83841be09f, 0x4b20a8, 0x7483941920a9, 0x4ba0ac, 0x6082f416a0ad, 0x7e82f416a0ad, 0x4be0ae, 0x7f82fc16e0af, 0x7f83bc19e0af, 0x7f830417e0b7, 0x8083fc1c20c1, 0x7083641aa0c9, 0x7883a41ca0c9, 0x7c83a41ca0c9, 0x7e83841ba0cd, 0x4fe0ce, 0x7f83841be0cf, 0x5420f0, 0x420119, 0x37ae119, 0x408129, 0x410129, 0x414129, 0x41c129, 0x37ae129, 0x40412f, 0x418141, 0x40c14d, 0x37ae14d, 0x40414f, 0x37ae155, 0x37ae157, 0x418171, 0x37ae171, 0x37ae179, 0x4581ab, 0x43c1ad, 0x4581ad, 0x4341af, 0x4441b9, 0x43c1bd, 0x4401c1, 0x4501c1, 0x4581c1, 0x4601c9, 0x4341cb, 0x4381cd, 0x43c1cd, 0x43c1dd, 0x4541dd, 0x4541e1, 0x4601e1, 0x40a203, 0x412207, 0x41a20b, 0x42220f, 0x43a21b, 0x44221f, 0x44a223, 0x452227, 0x45a22b, 0x46222f, 0x15009f84f826412f09744b0248, 0x35b9ac7, 0x3615af5, 0x37adbc1, 0x46005, 0x86005, 0x46007, 0x86007, 0x86023, 0x11402a005, 0x11404a005, 0xa4012007, 0xa4012005, 0xb401a005, 0x13405a00d, 0x11e00f, 0xa200f, 0xa2009, 0xa2021, 0x162031, 0x1a2051, 0xb601d, 0xb601f, 0xb6013, 0xb600b, 0xb603b, 0x104042019, 0xc405a029, 0x1c406202d, 0x8a043, 0x1c40a204f, 0x1c40a204d, 0xba05b, 0xbe05b, 0xb6053, 0xb604b, 0xce043, 0xce023, 0x1ca065, 0x1bc0ce027, 0xfa05b, 0xfe05b, 0xe605b, 0xd605b, 0x31c12e087, 0x324112087, 0x324132089, 0x11a08b, 0x11e08b, 0x15608b, 0x2b413a08d, 0x33415a08d, 0x27c11e087, 0x2bc11e087, 0x33c11e087, 0x33c15e08f, 0x16208d, 0x1a20b1, 0x13e09d, 0x13a093, 0x13a08b, 0x13e093, 0x13e08b, 0x17608b, 0x38414209f, 0x38414209d, 0x384142099, 0x3841820a1, 0x3041620ad, 0x34419a0c9, 0x3841a20c9, 0x1ce0e5, 0x1d60e5, 0x1e60e5, 0x1ca0c3, 0x1ca0a3, 0x3b41d20e5, 0x3a41ca0c5, 0x3a41ca0a5, 0x1fe0fd, 0x1fa0bb, 0x1fe0bb, 0x4041fe0bf, 0x12e017, 0x14e027, 0x15602b, 0x172039, 0x17a03d, 0x17e03f, 0x192049, 0x1b2059, 0x1b605b, 0x1d2069, 0x202081, 0x6e436c6323, 0x6f041fc07e, 0x198e1618aec56e004, 0x69c34862eb, 0x35edacb, 0x6bdb592305, 0xd656a7419804c, 0x6b2b4e22f3, 0x66f331e2cf, 0xcde663459e2cd, 0x66f331e2cd, 0x679b3722d3, 0xcf466e45b22d3, 0x33d19bd, 0x67a33762d3, 0xd0b66ec5b22d3, 0x685b37a2d3, 0x34259e7, 0xd0a679c15c02e, 0x34299e9, 0xd0b67a415c02e, 0x347da13, 0x3481a15, 0x3485a17, 0x69bb4822eb, 0x3539a71, 0x6a734de2f3, 0x358da9b, 0x6b235362ff, 0x3591a9d, 0x6b2b53a2ff, 0xd646a6c19804c, 0x35e9ac9, 0x6bd358e305, 0x3611add, 0x3645af7, 0x3669b09, 0x6cdb612315, 0x366db0b, 0x6d9366e31b, 0xdb26cd4636317, 0xdb36cdc636317, 0x6e4b6ca323, 0x1b92db18c8c1e0070, 0x6e536ce323, 0x1b94db28c8c1e0070, 0xde06e4c1f0078, 0x4340c20510248114086, 0x4540c20510248114086, 0x8701a00b00500238118088, 0x8801a00b00500238118088, 0x8901a00b00500238118088, 0x8981a00b00500238118088, 0x8a81a00b00500238118088, 0x8b81a00b00500238118088, 0x10d037817c0a004f825811c01e, 0x114037817c0a004f825811c01e, 0xd216854168034, 0xd916c2c1c0060, 0xd9b6c241c0060, 0xde06e4c1f807c, 0x1b9307e03e00f8078, 0x3781b9107e03e00f8078, 0xd20684c16c036, 0xd21685416c036, 0x1a6ed1f8bac180040, 0x1a70d208bac180040, 0x960182041, 0xc58628043, 0xa804b8258, 0x3780ff06002f416809c, 0x12c07002000c105f02e01600a0, 0x6bd464631b07e03801b4060, 0x359232318d83f01a807402e016c0b0044, 0x198c049022810c05b, 0x66e859e2cd, 0x6630130018, 0x12c04a00d00300148098048008, 0x9601620af, 0x116043, 0x116023, 0x1b66d858c6c0cc064, 0xdb16c240d4064, 0xcdd663403c01c, 0x372a05b, 0x6c8c0c805b, 0x1b64cc68c6c0ce05b, 0x19bccc6838414205b, 0x337005b, 0xc586282f2, 0x6f5b72605b, 0x288084022009002800c004, 0x6a685d605b, 0xbf829c0ce033816c0a000e, 0xd370b645a605b, 0xcdd0078038004, 0xd37684f37598c07f83a41ca0c903c816c072029, 0xe907283240c205b, 0xcdd033c11e05b, 0x35edac90ab03b01c20cf06683241880b004c823811807903381780a404c, 0xe083b81d20de068033c1920b0050023811804e, 0x3b01c20de06a83341920c405002300c004c, 0xdb2ea773d39ba07f83a41ca0c9033816c048008, 0x1bd7d7b6a774e19e9cdd09601fe0f807803b01c20c906201e40e206803381800b6009, 0x1acad4e853019806c02e012808800c, 0x5300e206c02d813408800c, 0x35eda9dd3867a737426412c05e02e015607f83e01e00ec07083341920c403c81c40d8068033816c0a004c, 0x35edac9d3869073742a012c05582300ff076038419e0cd0648310102079038819c0c005b0270130040008]
def ts : List Step := [⟨0x1b6516c8b4c1fe0e907283240ce05b,89,0x14d009204e004600fe004c009c0160155029800ec01e00aa013c055001d0153017e05480168096000800680a8015102640428084010701320400082014901fa052007c80f601d0036006c80510142028805600ad015c02bc0738142008602dc06a014b024e036c02d80b40150045c09f0023025e017c02d004f00a00184035006d00de01c00a20114008802d806a810101da03c401b00b001ac03b8086813f016400c406e80a5⟩, ⟨0x15009f84f812805401e40d006701800a4048008,11,0x230009802d004c005000f001b001604dc097804f⟩, ⟨0x3595a9d1918c6c1fe0e906d03401920c105e02e01600af046018009c040,13,0x14e00ac030c01900cf00b00178099003b0214042008380db⟩, ⟨0x1aca1918c6c5e62eb15004a01fe0e906d03241500a203c81c40ce060028813005202200f007002400a,41,0xbf02b003c0082005401180148068001302580408010001401c4048c080000c01fa001c07c002d028a052400c800302ae00f005500a0013a03a002880a8004604bc0278017016003b4078803a⟩, ⟨0x15009f84f825e12c01e4072029,6,0x460013005a005000f012f⟩, ⟨0x2a013e04a01500a203c81c40de068033816c052022,18,0xa280970006003000c015a004c00f0013803d0166028c05200a8004604bc02780b0⟩, ⟨0x14405b02100a4044009,5,0x145012e026005180a4⟩, ⟨0x6b2464631b18205501f80d403a016c0b0005,6,0x4a8012026600f805600ae⟩, ⟨0xd7b6b2737832318d85501fe0ec06783341920c404601d00c005b02c0130030005,11,0x4d80670141029e057402f013201de042807380db⟩, ⟨0x34dc2d307f83a41ca0c903c816c072029,14,0xa5013d01f003f408001020142028801880dd014a03ec07a8142⟩, ⟨0x1b6507f83a41ca0c9033816c098022,74,0x5f815e01e0041c082015f028a00c0017801400ba001c005815700140068014802b02b6056401d00e801b0036402880a10144028c05200e7008602dc06a014b024e036c02d80b40150045c09f0023025e017c02d004f00cc01b003781440228011005b00d501f4040407680f1006c0358077010d027e02c801880dd014a057000e8156002e014005800d7⟩, ⟨0xdb283fc1d20e5064819c0b6022,80,0x2b0014809601380246040007f00fd01f004100a4815f01c40064001800c026e009c01e80b3006a02fc068802900540038012009a015605800ae001d02ac040407680f1006c02c006b00e800a2028405100ac015e039c02180b701a803b8086813f0164052c01880dd014a049c06d805b016802a008b813e004604bc02f805a009e0140033006a00de051008a0044016c035400b80d7⟩, ⟨0x66f331e05b,7,0x31800b001501e403d005080a2⟩, ⟨0x6a705a60ff07483941c20c903c816c072004,45,0x11a0114000003c8139012600d001b005200ae01600680104024604a8096015f0040007800f8100003a03f407c80f80292000406b00d700a204bc02f805a009e014005080a20148040407681030062037405280e2⟩, ⟨0x35382d307f83a41ca0e106481e40b6039,9,0x1d02be052008200360122058c06b0050⟩, ⟨0x6a705a612806102a00d005b01c00c005a005,8,0x16000c04c001d0290041001b0091⟩, ⟨0x6d941fe0e907283240b6022,71,0x3b0008800d000a000009c8093006c0410081010001fa03e00a4800102ca05900b100fa020203b40818107024a0428089808e008404ec0b080170164034c06b00d701d0028405100a30148010c05b80d4022c052c086008d020a051801880dd014a049c06d805b016802a008b813e004604bc02f805a009e014003301440228011005b00d5⟩, ⟨0x17583940b6023,34,0x80010201fa041007b810702c40428076008e0022003409d8036000a0000000813a0162025004900900164035805180a4008602dc06a0116027c011005b00d5⟩, ⟨0x66e812605b,7,0x4d400b00150192031c05080a2⟩, ⟨0x9601fe0e106d03241820b505802b413e09c04702200c005c,23,0xfc02c8041008002fc040011e00fc0228044808700f201e003b803300a4013402c012d01b6034802700cc⟩, ⟨0x8a82000fc07083781b40c905802b414009c04702200c005c,9,0x3f00b202fc0208040023e020003f80d2⟩, ⟨0xd646a6c2980cc038816c05a00c,6,0x700240156042405600af⟩, ⟨0x4001fe0e907283241780b004e02280b6038,107,0x20001003e026c0164073004501be0100091004c00420384023807300e202280b500d801b402b007380db02160570097004e00c002140328089023c02040458120017e05ac08a814400cc04f00590044016c0354034808300c60594053801d029003a006b00990292008c028812f00be01680278050019802e406901250296030000b0135002a0284051013402d003e007e810002040410083810a011c04400a1810f0222005c06b814000840448087010c011a04140a300d3008602dc06a016602ce00c406e80a5⟩, ⟨0xcc607202300d0064831013e0970438104070008,10,0x53000901cc04d801b80450170037c07280b9⟩, ⟨0x1fe0e9072832416a0b004e02280f205b,104,0x1c605b001400de01c804840b6807a01160218090011b006a04ac0b480d90158039c07f80fb01ea0508069015c025c02e402700cc0180005809a8015026805a00a0004201a601a0042006400c0021403280bf02d604540a20066027802c802200b601aa01a4041806302ca0590092814b014e00740a400e801ac02640a480f801fa04000810104020e050c0878112021c04300468105002e035c05080a202140238088011102cc059c02180b701a8051801880dd014a008c028812f00be01680278050⟩, ⟨0x1a6ecf38bac4b017009703c016207903881a00ce029,21,0x1000440270016002b004e006c01a80fc025604e0068005101fe03ec0800102014e008c097805f⟩, ⟨0xff07483941920c004e02280f205b,106,0x6f012102d805b4098012b01b203fc07d815c025c0138030008500ca05b8043011b00ec021c08e007a0116048005f816b00d2020c031809900a203300b781150288019809e00b2008802d806a806e01080190033808200c405940b20149014e008c097805f01ac00740a400f50284013c028005a01d002e406901250296030000b0135002a0284051013402d003e007e810002040410083810a011c04400a1810f0222005c06b814000840448087010c011a04140a300d3008602dc06a016602ce00c406e80a5⟩, ⟨0x7f83a41ca0c904e02280f205b,105,0x46005c012809081310080013402c017000f001d404080890110022c043016e023c0474090011b02de02fc0b5811500dc01a403381440108020c041006600c8018c031016502c80358074005b00a2011005b00d5027802c807a814201a4029c00e814801320524011812f00be016802780500172013806601250296030000b0135002a0284051013402d003e007e810002040410083810a011c04400a1810f0222005c06b814000840448087010c011a04140a300d3008602dc06a016602ce00c406e80a5⟩, ⟨0x3fc1d20e5064827011405b,93,0x860236048409c004600aa03f009480bf003600700b5800a00d4019804781150250049c0b880c00198013800b0135002a03a002d80510168036c075013c0164011005b00d501f603d40a100d2024a052c053815c025c026400181490142028800e8148004604bc02f805a009e014005c813402d003e007e810002040410083810a011c04400a1810f0222005c06b814000840448087010c011a04140a300d3008602dc06a016602ce00c406e80a5⟩, ⟨0x1ac8d2003fc1f00f007603941c20d006202a013a08a044021c0f0068033816c052008,70,0x1c00560090009403e807b00e8021c043011c0236030409c005501f804a4025801b003803800b5800a00d4019804781150250049c06a00d6015e02d007380db01d404f0086008d020a051805b80b2008802d806a80fb01ea050805380990006052407c00fd0200005c0b3803101ba029406b80a10144008c05f0051025e017c02780cd⟩, ⟨0x5c01fe0f007603941c20dc06d034019a0c4058028011c08c04502200e2068030012806002d,20,0x8203a402f002a0070009005580480072020403e807b0116021c04301200238046c06a00d6⟩, ⟨0x1fe0e9072832411405b,96,0x154051c01d80c2013605d0025816f02d60454037006900d6019c0a2008401060208033006400c601880b2816402e6033405f0172017204d006b00e801b0036402d8051015e039c02200b601aa04f005900f502840348092814b028001080698106014e057000e8148025c02640a480a10144008c097805f00b4013c028016801f003f408001020208041c085008e0220050c08781110224059802180b701a80438086008d020a051800b81670062037405280d7⟩, ⟨0xff074839419205b,36,0x26a005800a80ca019005d407c00fd0200040808201070214050c047010f022004480888166002e059c087010c011a04140a3003101ba035c05080a2014a010c05b80d4⟩, ⟨0x9402a00f206801a80b4052008,4,0x16007800c80a7⟩, ⟨0x4a01500a2034019c0b604201c00b4052022,9,0x145000e000c006000b01460290053815c⟩, ⟨0x3b01a00bc05802b41540a40500238118088,4,0x238021c0390047⟩, ⟨0xe9072832411605b,85,0xd002f2033805d012c026c008000a017800a6048c0bb8066023004980a2011401a40444092013b02200238085010702b8041000e80f3020403e407d0100020203f407680f801e204d400b80360062005800a813a0272032c06500c8017a02f005d80d601ae03a006c00da00b6008c028812f00be016802780500142028805280b4008602dc06a0116027c011005b00d501dc043409f80b2029603ac0bb00b5⟩, ⟨0xdb36b2b3ce31b1798bac5a6258094030015c068032010006002d0148078038008,18,0x9b80030036052409d80f8011c03f007e810a0200041c096010401e204ac07f80fb⟩, ⟨0x2eb12c04a01ca0c005701a00b604001800b4052008,34,0x81812c020e040008500fd011c03e009d81490160024401b017b01ac02840510043016e035008b013e008802d806a80ee021a04fc05900f5002e059c06b8142⟩, ⟨0x5301fa0f007603941c20c405882280d805b02180b4018004,41,0x3900b8054c0b5807c022e04280430112011c0464021013b000002c005480930164034c06b00d70148010c05b80d4022c04f802200b601aa0310062810e021802340828146006203700528001⟩, ⟨0xa604a01fa0f007603941c20c405882a0114079034016c052008,40,0x20203f8076800601e2051401b017d01f00524001801a001e0030005802002f8035801180a10144028c05200ee021a04fc059009f01a00144097805f0270013c00b81670062037005280d7⟩]
def os : List (Nat × Nat) := [(342,0x1b6516c8b4c1fe0e907283240ce05b), (343,0x15009f84f812805401e40d006701800a4048008), (344,0x3595a9d1918c6c1fe0e906d03401920c105e02e01600af046018009c040), (345,0x1aca1918c6c5e62eb15004a01fe0e906d03241500a203c81c40ce060028813005202200f007002400a), (346,0x15009f84f825e12c01e4072029), (347,0x2a013e04a01500a203c81c40de068033816c052022), (348,0x14405b02100a4044009), (349,0x6b2464631b18205501f80d403a016c0b0005), (350,0xd7b6b2737832318d85501fe0ec06783341920c404601d00c005b02c0130030005), (351,0x34dc2d307f83a41ca0c903c816c072029), (352,0x1b6507f83a41ca0c9033816c098022), (353,0xdb283fc1d20e5064819c0b6022), (354,0x66f331e05b), (355,0x6a705a60ff07483941c20c903c816c072004), (356,0x35382d307f83a41ca0e106481e40b6039), (357,0x6a705a612806102a00d005b01c00c005a005), (358,0x6d941fe0e907283240b6022), (359,0x17583940b6023), (360,0x66e812605b), (361,0x9601fe0e106d03241820b505802b413e09c04702200c005c), (362,0x8a82000fc07083781b40c905802b414009c04702200c005c), (363,0xd646a6c2980cc038816c05a00c), (364,0x4001fe0e907283241780b004e02280b6038), (365,0xcc607202300d0064831013e0970438104070008), (366,0x1fe0e9072832416a0b004e02280f205b), (367,0x1a6ecf38bac4b017009703c016207903881a00ce029), (368,0xff07483941920c004e02280f205b), (369,0x7f83a41ca0c904e02280f205b), (370,0x3fc1d20e5064827011405b), (371,0x1ac8d2003fc1f00f007603941c20d006202a013a08a044021c0f0068033816c052008), (372,0x5c01fe0f007603941c20dc06d034019a0c4058028011c08c04502200e2068030012806002d), (373,0x1fe0e9072832411405b), (374,0xff074839419205b), (375,0x9402a00f206801a80b4052008), (376,0x4a01500a2034019c0b604201c00b4052022), (377,0x3b01a00bc05802b41540a40500238118088), (378,0xe9072832411605b), (379,0xdb36b2b3ce31b1798bac5a6258094030015c068032010006002d0148078038008), (380,0x2eb12c04a01ca0c005701a00b604001800b4052008), (381,0x5301fa0f007603941c20c405882280d805b02180b4018004), (382,0xa604a01fa0f007603941c20c405882a0114079034016c052008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 342 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x29193a49624aa254923891447c233105c80a3fe1fe8fec7a63ce1e48ee46fc3621b00d7c6bc35c1a78d1c6863291908c406182f01778bb45ce2c41608aa453228b142094c47a1ea0f185c42c2100078037c1960a6052828c14009e04782340fc06803281840ae049 else (if page<2 then 0x5532a8d4f8a7b53aa9d14c2a6052f294949ca3251828b54549ac4cba64d2a094949a24cd25c90e46fa34119a8cc465a3291488a1435a0410188083fe9ff0fec7be3cc9df8ef47783b81dbcedc7623ad1c8ce367183889bccdc865f32f18d8c665cf2ce961ca84541 else 0x72ab94dca2e50727b935c96e4770e3869c30e14702b7c9bd6dea6f13785bc0ddf6edb761ba2dc96e3b6f5b42da06cf3671b30d8f6c73629b10d816be35d1ae0d656b1355daacd4c6a33515a84d4169db461a1eb18589ac49622b10587ac39616b0a584ac21566ab2)) else (if page<4 then 0x87043761b90d986c435a1a90d3868c34219f0c5862430a06701c804c022002fef7dbbebdecaf5e7adbd69eaaf517a83d3de98f4b7a43c0dde0eec7743b3dd9cecc760bb01d7eebe75ebad9d66ea274cba61d2ce9373db9d9ceae72738b9c1cd4e6372db961caee56 else (if page<5 then 0x969cb4a55b29b9494a1e50d272935c9a24cb25f92bc95a49524992048c2449222910c86e435211907c83a40f20590145d62e51658b2458e2c51618b0451e28712f894449a2491228904472235111887c43a21710888344122010ff87f43ee1f50f887bc3c21d10e4 else 0x27293939c94e4672138f9c5ce267093839be4dda6db3689ad4d5e62d310986cc225b52d7))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3390 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3390 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 16, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 144) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
  by_cases hh64 : i<64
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg144 : ∀ k : Fin 64, 3390 ≤ seedRef (144+k.val) ∧ seedRef (144+k.val) < 3790 ∧ seedMask (144+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (144+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg208 : ∀ k : Fin 9, 3390 ≤ seedRef (208+k.val) ∧ seedRef (208+k.val) < 3790 ∧ seedMask (208+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (208+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 144 ≤ i) (hi : i < 217) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  by_cases hh208 : i<208
  · have h := origin1Pg144 ⟨i-144,by omega⟩
    rw [show 144+(i-144)=i by omega] at h
    exact h
  · have h := origin1Pg208 ⟨i-208,by omega⟩
    rw [show 208+(i-208)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg217 : ∀ k : Fin 25, 3790 ≤ seedRef (217+k.val) ∧ seedRef (217+k.val) < 4190 ∧ seedMask (217+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (217+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 217 ≤ i) (hi : i < 242) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg217 ⟨i-217,by omega⟩
  rw [show 217+(i-217)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 3790+(i-3790)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-3790) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg242 : ∀ k : Fin 49, 4190 ≤ seedRef (242+k.val) ∧ seedRef (242+k.val) < 4590 ∧ seedMask (242+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (242+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 242 ≤ i) (hi : i < 291) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  have h := origin3Pg242 ⟨i-242,by omega⟩
  rw [show 242+(i-242)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg291 : ∀ k : Fin 31, 4590 ≤ seedRef (291+k.val) ∧ seedRef (291+k.val) < 4839 ∧ seedMask (291+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (291+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 291 ≤ i) (hi : i < 322) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg291 ⟨i-291,by omega⟩
  rw [show 291+(i-291)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg322 : ∀ k : Fin 8, 4839 ≤ seedRef (322+k.val) ∧ seedRef (322+k.val) < 4976 ∧ seedMask (322+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (322+k.val)-4839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 322 ≤ i) (hi : i < 330) : 4839 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4839) := by
  have h := origin5Pg322 ⟨i-322,by omega⟩
  rw [show 322+(i-322)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4839 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4839) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4839+(i-4839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg330 : ∀ k : Fin 12, 4976 ≤ seedRef (330+k.val) ∧ seedRef (330+k.val) < 5013 ∧ seedMask (330+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (330+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 330 ≤ i) (hi : i < 342) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5013 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4976) := by
  have h := origin6Pg330 ⟨i-330,by omega⟩
  rw [show 330+(i-330)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5013) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (i-4976) := by
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt6 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5013, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs242 : i < 242
  · by_cases hs144 : i < 144
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs217 : i < 217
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
  · by_cases hs322 : i < 322
    · by_cases hs291 : i < 291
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
    · by_cases hs330 : i < 330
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
theorem osLen : os.length = 41 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 41, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<41) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<41) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7]
  by_cases h : i<5013
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5013 < 41 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5013) hj
    change Sat f (wantedMask (i-5013))
    rw [q]
    exact outGood f good _ hj
