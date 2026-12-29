import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x49802800c004, 0x10e004, 0xe806402a005, 0x2a806402a005, 0x1680a404a005, 0x3280a404a005, 0x1a80b404a005, 0x3280b404a005, 0x32812408a005, 0x32815408a005, 0xad810c006, 0x9402a00700300148098048008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0xae811400a, 0x9601b007803001680a804800c, 0x9602b00d803c01800b404800c, 0x9602b00d803c01800b405400c, 0x9702b80dc03001780a804c00e, 0x9702b80dc03e01800bc04c00e, 0x9702b80dc03e01800bc05400e, 0x1f80bc04e00f, 0x3780bc04e00f, 0xb08124012, 0x1c80d4032015, 0x4c80e4032015, 0x492018, 0x4c80e4042019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x1c80dc06a019, 0x2080e406a019, 0x3c80e406a019, 0x2080e406e019, 0x3c8104072019, 0xb3013801c, 0x1e80d405a01d, 0x2080f405a01d, 0x3e80f405a01d, 0x3e810407a01d, 0x3e81840ba01d, 0xb3813c01e, 0x2080fc05e01f, 0xa0030010004101e00e0060020, 0xa0030010004101f00f0060020, 0xb48144022, 0x9702b80dc03e01800bc054026, 0x3380bc052027, 0x5480e4052027, 0x3780bc056027, 0xb60150028, 0x4b2028, 0x3881a40ca029, 0x3881a40ce029, 0x5882a414a029, 0x7482c4152029, 0x5680f405a02b, 0x4ba02c, 0x3e810407a02d, 0x3881b409a02d, 0x3881b40ca02d, 0x3e81c40da02d, 0x97015a02d, 0x3f810407e02f, 0x3881bc09e02f, 0x3881bc0ce02f, 0x3f81c40de02f, 0xa0030010004101f00f0070030, 0xb803c00e206e03601a00a0030, 0xb803c010007103601a00a0030, 0xb803c010007103701a00a0030, 0xb803c010007103701b00d0030, 0xd903c81740b40598288124032, 0xba817403a, 0x4081f40e2041, 0x4081fc0e2041, 0xbc8184042, 0x33815c092047, 0xe403a01a00c90630310110048, 0xe603b01b80d0066831011804c, 0x4fa04c, 0xbf819c04e, 0x4fe04e, 0x7881c40d2051, 0xc101a8054, 0xc281b405a, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xc501c8064, 0xc581cc066, 0x3f81c40de067, 0x7881c40da069, 0x7882040e2069, 0xc681d406a, 0x7882040e206d, 0x542070, 0x7883a4162071, 0x8083c4162071, 0xc881e4072, 0xfc03e41ec0f40740360170078, 0xfc04001f20f40740360170078, 0xfc04001f20f60740360170078, 0xfc04001f20f607a03a0170078, 0x5b826412e087, 0x5b827c12e087, 0x67832418e087, 0x73832418e087, 0x492098, 0x708364192099, 0x7c83641aa099, 0x70837419a09d, 0x7e83841ba09d, 0x7f82fc16e09f, 0x7f83841be09f, 0x4b20a8, 0x4ba0ac, 0x7e82f416a0ad, 0x4be0ae, 0x4ca0b4, 0x7e83e41ea0b5, 0x7c83dc1ae0b7, 0x7c83dc1ce0b7, 0x7f83e41ee0b7, 0x7283341920c5, 0x72835419a0c5, 0x73833c1920c7, 0x7c83641aa0c9, 0x7c83841b20c9, 0x7c83a41ce0c9, 0x7f83841be0cf, 0x7e83e41ea0d5, 0x8083f41f20e1, 0x8083fc1f20e1, 0x7e83e41ea0e5, 0x5420f0, 0x410129, 0x414129, 0x37ae129, 0x40c12d, 0x42812d, 0x37ae12d, 0x37ae12f, 0x410141, 0x418141, 0x37ae141, 0x37ae171, 0x4441b3, 0x44c1c9, 0x4541c9, 0x4541cd, 0x4381e1, 0x4481e1, 0x4441f9, 0x4501f9, 0x4581f9, 0x412207, 0x41a20b, 0x42a213, 0x43a21b, 0x44a223, 0x452227, 0x45a22b, 0x9704b0248, 0x15009f84f826412f09744b0248, 0x6d43672317, 0x34a9a3f, 0x35b9ac7, 0x3615af5, 0x3671b23, 0x36cdb51, 0x3729b7f, 0x37adbc1, 0xe005, 0x26005, 0x46005, 0x86005, 0x46007, 0x86007, 0x4600b, 0x46013, 0x86013, 0x64012005, 0xa4032009, 0x7401a005, 0xb401a005, 0xbc03e00f, 0x13c05e00f, 0xa200f, 0xa2021, 0x162031, 0x3e01d, 0x3a013, 0x3a00b, 0x7601d, 0xb601d, 0x7601f, 0xb601f, 0xb603b, 0x13a01d, 0x8403a019, 0x104042019, 0x1c40a204f, 0x1c40a204d, 0x1c40a2049, 0x1c40c2051, 0xce065, 0xd6065, 0xe6065, 0xca023, 0xd6067, 0xe6067, 0xce023, 0xe606b, 0xe6023, 0x1a40ca045, 0xde06b, 0xd602b, 0xfa073, 0xfa06b, 0xfa05b, 0xfa03b, 0xfe073, 0xfe06b, 0xfe05b, 0xfe03b, 0xe605b, 0xe603b, 0xd603b, 0x2040fa05d, 0x2040fa03d, 0x1f40da05d, 0x2040fe03f, 0x116087, 0x126087, 0x146087, 0x14608b, 0x146093, 0x1860a3, 0x16208f, 0x16208d, 0x162089, 0x1620a1, 0x1a20b1, 0x13e09d, 0x13a093, 0x13a08b, 0x17609d, 0x1b609d, 0x13e093, 0x17609f, 0x1b609f, 0x1b60bb, 0x2c415e0a9, 0x3c41620af, 0x2c415a0a9, 0x3c41620ad, 0x3c41620a9, 0x1ce0e5, 0x1e60e5, 0x1ca0a3, 0x1e60e7, 0x1ce0a3, 0x1e60eb, 0x1d60a3, 0x1e60a3, 0x1fe0fd, 0x1fa0f3, 0x1fa0eb, 0x1fa0db, 0x1fa0bb, 0x1fe0f3, 0x1fe0eb, 0x1fe0db, 0x1fe0bb, 0x1e60db, 0x1e60bb, 0x1d60db, 0x4041fa0dd, 0x14e027, 0x166033, 0x172039, 0x18a045, 0x18e047, 0x1ba05d, 0x1da06d, 0x1ee077, 0x202081, 0x36fe323, 0x11603c01800b105702b0150030, 0x6f041fc07e, 0x198e1618aec56e004, 0x34e1a45, 0x69c34862eb, 0x35edacb, 0x6bdb592305, 0x6c935ee30b, 0xd09679415c02e, 0xd656a7419804c, 0xdbf6d9c1e0070, 0x6e541f0078, 0xd0b67a415802c, 0x6b2b4e22f3, 0x6dfb6a231b, 0x66332be2c3, 0x337198d, 0x66eb31a2cf, 0x337598f, 0x66f331e2cf, 0x66eb31a2cd, 0xcde663459e2cd, 0x66f331e2cd, 0x33cd9bb, 0x67a33762d9, 0x679b3722d3, 0xcf466e45b22d3, 0x685b37a2d9, 0x67a33762d3, 0xd0b66ec5b22d3, 0x34259e7, 0xd0a679c15c02e, 0xd09679415802c, 0x34299e9, 0xd0a679c15802c, 0x347da13, 0x3481a15, 0x3485a17, 0x34d9a41, 0x34dda43, 0x69bb4822eb, 0x3535a6f, 0x6a6b4da2f3, 0x3539a71, 0x6a734de2f3, 0x358da9b, 0x3591a9d, 0x6b2b53a2ff, 0x35e9ac9, 0xd7b6b241ac056, 0x3611add, 0x6c2b5ba30b, 0x6c8b5ea30b, 0x366db0b, 0x6ce3616315, 0x36a1b25, 0x6d43646315, 0x36c9b39, 0x6d9b67231b, 0x6d9366e317, 0xdb36cdc636317, 0x3725b67, 0x6e536ce323, 0x3781b95, 0x10d031814c096047022010e006, 0x115031814c096047022010e006, 0x112037817c0a004f825811c01e, 0x11303d01d80e80728310148064, 0x11603d01d80e80728310148064, 0x11404001fa0f4076037017807c, 0x1a9cd368bcc190048, 0x1acad378bcc190048, 0x6f5c08802400a0030010005, 0x8480a00300100038018008, 0x6f5c0a00300100038018008, 0xdeb82700b803c010007402800c, 0xdeb83980ec06e034019c08c026, 0xd22685c168034, 0xd1f6794168034, 0xd20684c168034, 0xd216854168034, 0xd916c2c1c0060, 0x1b24d7a8c2c1c0060, 0x6e541f807c, 0xde06e4c1f807c, 0xd20684c16c036, 0x34819e505b02d006c034, 0x3485a1305b02d006c034, 0xd366954180040, 0xd376904180040, 0xd38690c180040, 0x1a6ed1f8bac180040, 0x1a70d208bac180040, 0x6f0772a0f3, 0x5a4043, 0xcaf04001fe0e807383841b80d8068032412408a0300120014006, 0xcc60aec124004, 0xa801e20b1, 0xa804b8258, 0x7201d00d8068032418c088, 0x337409c049022810c03b, 0x33702cf, 0x33702cd, 0x12c04a00d00300148098048008, 0xd3766e45b20ba04f008803a004, 0xcc60aec124086, 0x33180a3, 0x9601620af, 0x663018600a, 0x36a20ff, 0xc58628073, 0x6ce347e30b1798390174073, 0xdc96c2c1fe0e4, 0x66e013e086, 0x116043, 0x116023, 0x186023, 0x1b66d858c6c0cc064, 0xa8428007d02080f805a020, 0x33c8022, 0x1a12cf284b815c06e01f00c004c00e, 0x6578576086, 0xcdd663403c01c, 0x1b94d918c6c0e4064, 0x6d441fc0fd, 0xb803c00fe07103601a00a0030, 0x66e0124004, 0x5a4087, 0x4440e806c03401920c6061028812408a, 0x12c050010004101f00f0060020, 0x1b66d858c6c1cc0e4, 0x372a322, 0x6e4c614073, 0xc886340db, 0x1910c586280e6, 0xd6e8c681e60da, 0xc586280eb, 0xd858c8c63430a, 0x337005b, 0xcf366e010c022, 0x6d436462f2, 0xc586282f2, 0x372a0db, 0x66f331e0bb, 0x337400b, 0x3374023, 0x67a3374043, 0x6d43646023, 0xb385980db, 0x67981b6022, 0x66e003c01c, 0x66f331e05b, 0xdb26c274de31b, 0x1af518d83940cc05a, 0x6bd46340e5, 0xdb383f81e407d, 0xd3783940e605a, 0x69bc6340e5, 0xdb369bc6160e5, 0x6798144004, 0x24c086004, 0x1b6507f03f01e403b, 0x372a03b, 0x35ea2ea, 0x6d441fc0ea, 0x372a30a, 0xd9cec2c64630a, 0x6bdf4822f3, 0x1b94d9c8c586280f2, 0x6d9361606a, 0x1820b1, 0x9601620a9, 0x33cc2d9, 0x6bd46360a3, 0x6bd41b40a3, 0x66eb31a0bb, 0x347f9ba060028c084040, 0x337003b, 0x33700bb, 0x6d446460f2, 0xda86c8c6340e4, 0x1b23d6e8c681c80da, 0x1b7edb3ec934de30b17989601fe0f0058819404802000a0038010005, 0xd0a679c2580f105881f406a005, 0x69001680b104f00e406a019, 0x1b95d7a8c2c1700b705902c413e09603f01e00c0036, 0x3729b23d6ee9bc1b405a, 0xd6ee9bc5e625807803681700b705a02c413e09603c016807403601a80bc04402000e8050010005, 0x1bd7d656a746280fd07c83a01b80b405882b01500a203880f005a02400a0030010005]
def ts : List Step := [⟨0x34800b405880e406a019,81,0x17503bc076408e816d004c001803100610288060c08081dd024e023809480ad02b405640ea817f025a06940b081dc016e02e4064806a034000940c980fa01ea07680ab015202a005380be804b03a8074c054014f0298013802b81b6031c06b00c38188026404f001781d202ee06d00d981b2028204e80a18146023400880100018031a05e805381450280073801a01cd006a00700e60021⟩, ⟨0xd20e6e0180040,27,0x49c0978129035c05640ea817f034a05840ee015602a405400a6817e0096015c0db01d403a606b00c381880150053c0a5817b⟩, ⟨0xd208bcc180040,9,0x1c502fc05480978150024e05380e4817b⟩, ⟨0x6e575ea2f2,7,0x6b80ab01d502fe071c0d28161⟩, ⟨0xd7a8c8c6142f2,9,0x1af02b005780e401600356055c05481e2⟩, ⟨0x1bc1d85e9bc614073,6,0xc90123037c069807180df⟩, ⟨0x1bc1d7ae9bc6142f2,9,0xe100ae048c08a011000c807900f180a9⟩, ⟨0xd91ebd75ba2f2,9,0x1d7034e06f00b00130015606b805601e2⟩, ⟨0x3781b0bd6e8c886140da,11,0x57c0bb01a403520430083010400c8038c06e8057⟩, ⟨0x1bc0d85eb7464430a,9,0x15f032e069806a00d100c8069c08a01e7⟩, ⟨0x6bd74de2f2,9,0x1e803ca078c0ab01e6015202a00a7814b⟩, ⟨0x6f045d40f3,5,0xe20096048c08a8110⟩, ⟨0x6f046442ea,7,0x44c025812301c8037c03201ea⟩, ⟨0xc285d4073,5,0xfd0096015c07200e3⟩, ⟨0xc285d40f3,5,0xc70096015c08a8114⟩, ⟨0xd378c281e403b,13,0x1ba00be070c08b0112021c015c07280c702a802a00a7814b⟩, ⟨0x5e42d2,5,0x2f032c03bc0270180⟩, ⟨0x198c179024811400a,5,0xb1009c06080c7000e⟩, ⟨0x3374043,12,0x248003800b800a000207080ca00b6016602c40d90134⟩, ⟨0xb405880e406a019,27,0x67006280c3009607440c7004e03e206c809f81ef028e05f80be014d02a005480f481e102f6077c01a01cd006a008400e01cc⟩, ⟨0x5b22d306002d0080034,14,0xa6817c02a005c80a9014303d204f00f081e002f605c40a001ce⟩, ⟨0x33742f216c8b4c168034,19,0x67006280c3009604980a6815002a407a40a48172028604f00e88132031c01380d901f1⟩, ⟨0x69c34862f3,6,0xa90150038a05380930149⟩, ⟨0x34299e70a003c416207f02080f804001d,9,0x2e009a009c03081440306040405f81cc⟩, ⟨0xdbf6ce74299e712c05001d40b103f810404001d,15,0x9c0d1803b009a0610096008803ec057002f804101c002fc0a0818d⟩, ⟨0x6e575eba14cf3e6e04b00b805b82d016207802080d803c019,49,0xa101280590025011900e6076c0ba002a02da00a40ba80720216048c0fb8002017201a80d0019301f4032001581b801e003cc06501d4031804c80908092015a05640d5015a014c07540d2817f02c202a80ab0057035806d80c40187⟩, ⟨0xdbf6d9c162070,3,0x60c0960061⟩, ⟨0x1a14cf3896016202c,5,0x88020206100a2003b⟩, ⟨0x36fdb390a003a816207d02080f805a020,11,0x4b0026015c030600b802f81980078037005f81cc⟩, ⟨0x66e85b22d305a02c4072019,111,0x58803480a000da0260052005800ea01c4042806b010200e808c017400a605a40d180140026033806580cd009a01100fc815c00be0380091810b02ea07ec0b600ba03f4062c05b80ae001c068007b80f6004a00b005d80c003f006a8053015a02b2024804781d5024205fc056812d034a05840ee00aa02ac05480a88150029c05280258057036c07500e981ac030e0620099013c0282050c0bc817203ea04bc0540127029e07240a601f4031a00d4012001e004603280f980bf01e003c807980f4039804680d9014802e205000e701f2⟩, ⟨0x33742d905a02c4072019,22,0xce00c50186012c0a5014e02a005480e801b603a204d8099818c005e07bc0fe0171028007380f901b3⟩, ⟨0xb60162028,3,0x73401a0035⟩, ⟨0xd20e6e8180040,16,0x3380314061804b02fc05340e88150031c054802701e903c205ec0d901f1⟩, ⟨0xdebeb2b53a31412e09601fa0f906e02d01620a203880f005a02400a0030010005,6,0x3101de011001000c201cd⟩, ⟨0xd7a8c6c628071034816808a029,4,0x376016801b80d8⟩, ⟨0x1a12cf2896016202c,5,0x88020206100a1003b⟩, ⟨0x1bc1dbf6ce7595a6f18b0c506082f307e83e41700b705882a012c08703c016808a02f0148090010005,36,0x14602700b1806500d80208040008402d20158004000900b401ec0dd805b00620460006020103f2057002f80e00246042c05f80f001e402b80a90150029c022c05681aa⟩, ⟨0x6e57673acad37e84b3ca3141820bcc4b00b805b82c412c08703c016805202000e8050010005,41,0x33009200300808201001e00400fc80e801cc05700b6805f005003700ba820302d40010101012a039a063405f815202a0053809681210116023804980ad035402980ea81a502fe058406400b9⟩, ⟨0x37ae0f005701fc0e206801800bc054026,8,0x9003a405e80300024023c0498044⟩, ⟨0x36cdb23d6ee9bc6160da,4,0x3ae05700e000aa⟩, ⟨0xdcae84b3ca0f005702040e206c03400f4060026,14,0xcd00bd01d2067c0220123021605d4073808f012602b40b0812a⟩, ⟨0x6e574dfa12cf28c2c5e60f907803081620a9051024811407103280e405a029,53,0xa10132068802c8086010201fc041817402d2014c09180ce019a010802200470092081c0950010006403f80800039017e03cc07a008e012602b40a8812702520564002803600b6033c05301d5034a05fc0b080aa02ac05480a8014e017407040a0003e⟩, ⟨0x3783b7edb3ec934de30b17989904b00f005882000d806803280e405e0270120064010005,22,0x368019014a01480ec00540246033005f0016008401100238049017e024c05681f90308022003b818d⟩, ⟨0xdca83c015c0ad04081c40d806801e80c005e02d,14,0xa00bd01d2067c0220123021605d4073803a011e024c0568161⟩, ⟨0x6e576cfa6fd0967946162f313203d81e00c2058828810e06501c80b4052019,62,0x51009501360614033806c010402040ba0169019c03340230033001e0828090020900ea04a80c2018d001801d0104003e017402fc07900f4023402e007500eb025a007c045808e012602b4093812902b2022000281c1028000d80fc812100b6033c05301d5034a05fc0b080aa02ac05480a8014e⟩, ⟨0xd09679416202c,4,0xe804001010142⟩, ⟨0x372bb67d37e84b3ca30b17989901e00c205b82c414408703280e4052019,17,0x7b00b6082c067812d003e02980ea81a502fe0584055015602a405400a7020c⟩, ⟨0x34259e512c04a016206803380a4048008,5,0x31025406240c680bf⟩, ⟨0x6e574259e507802b815807103701b00d0030016809804800c,7,0x81c0080049011c024c0568161⟩, ⟨0x6e576cfaf6d37e84b3ca2f307c83dc1e00e807282dc1620ae05602900d0067032009804800c,36,0x12c028c028016600fa04ac01e811e041e05a4027811c02dc021c0ba805c02a606f4091807a00f8047c05f80f201e805400a700ad02fe058409381f9024206941060103⟩, ⟨0x1fa0f907b03b01d00e506683101700b105201e00c804c,12,0x22e014403400970136028c051016602ca03c407a0087⟩, ⟨0x372bb67d37e84b3ca30b17989901e00c205b82c414408702d00e4052019,54,0x1805602d401f808d8211025605d401e803f023c083c0218210025400c801c00fe020000e403a020e006e06ec0df805a041a02fc08d00b8025a007c04580ad02b405580a90127025004a40ac81d502fe05840a8014e03f204840d28004017408300e08140⟩, ⟨0x19ba05a02c4072019,108,0x302016c038006e041c04ac0ba016900aa033006700cd02d806f405d8175004a06e0101820402d401a400d801900da0290095007400ea018803180ff0204040410900ba000808300fc82060250049c09480a602b4056404581d5024205fc056812d034a05840ee00aa02ac05480540150029e0538098814c02fa005c027004b01d603a802b818e03a8074c0d681ac031004c805780ae027607040db814002f005c40bd01ff005e074805c001e003e00740ff01fd014e05c00cc81f1036606c805f80f40398046803c01f2⟩, ⟨0x19bb06002d0080034,14,0xbe0172029a050c0a8013e02a407bc0f481e102f605c40a00139⟩, ⟨0x19bb1790b64168034,12,0x29a04940a8016f02a404fc0f481ef029205c80a1813a⟩, ⟨0x5a02c4072019,17,0x12f024e07d40e4821502e4050c09d01fe003c08500b881400272084c0f901cc⟩, ⟨0x6e575ea2d2,10,0x1781b502ac07400ea817f038e06c00d28161⟩, ⟨0x1b94d91eb74644023,6,0xd481a700c8067406b80d2⟩, ⟨0x6bd46440a3,3,0x69c0e801cf⟩, ⟨0x1af5d6ee6f06442d2,21,0x1b900ae0450092015600c8005c007000a000008600ca80d7016a02d005900b0005e08640d08217⟩, ⟨0x1b66d7a8c8c0cc023,7,0x6ac0ab0197036a034805480ab⟩, ⟨0xda86bd46460a3,6,0xab01ab03ac073c08280a9⟩, ⟨0xd7aeb773782d2,8,0x4360354017821c0156058010d0217⟩, ⟨0x66f331e2ea,9,0xf50056009406280c3009606c409a8138⟩, ⟨0xd6e8ba814609d,17,0x1a402c0055402f806400ae071007280e4018e012c07c80f8020a041c084810a⟩, ⟨0xd6e8ba814609f,17,0x1a402c0055402f806400ae071007280e4018e012c07e00fb020a041c084810a⟩, ⟨0xda86c2c14606b,8,0x14c056002d805a01a603400828107⟩, ⟨0xd6e8ba814601f,22,0xf5817602c0057c0ba81bd0348017c1108155038c015c089810f01fa012c06300c5020a041c084810a⟩, ⟨0x1addd3766f05d42d91690b0c576004,36,0x2c007ac0ba8176037a057c0d2005f044205540e300570226043c07e818a0188009409b802b0444088010f810a0212041c082802f016404c800501310248066c0d0821e⟩, ⟨0x1addcde0ba85740a3,10,0x128137018400ac00702220440087c0c600ed⟩, ⟨0x1addcde0ba85a42ba,5,0xe032a02d00178224⟩, ⟨0xb08046004,5,0x17000002d405a00b2⟩, ⟨0xd6ee9bb3782ea16c8b48576004,13,0x25026e030401580170444088010f818c01dc00bc1130223⟩, ⟨0x6b774dd9bc1750b645a42bb,32,0x2c007ac0ba8176037a057c0d2005f044205540e300570226043c07e804b0188030c012813700560888110021f031804280848107020a00bc0580227⟩, ⟨0x66ec5e62d9,21,0x228044a05280a7015002a4087409f813d028e07d4054012f029e049c0a601c9029005180a1813a⟩, ⟨0xda868fc6162f30730390174073,4,0x14c016c0c880d4⟩, ⟨0x1a3f1910bcc1e40ea07303901b40ba,9,0x22a0260015c02f80e301ac02b003201a5⟩, ⟨0x66eb31a05b,3,0x67006300c4⟩, ⟨0x1798b645a60a3,25,0x1860096087c054014a029e05380a60150029005480a301d0028606d809e01d1026c04cc099018c01dc03b40760229⟩, ⟨0x1b65d6e8c681b403b,6,0xe18111021a06a402f80e5⟩, ⟨0x6d941d603b,4,0x38604440868108⟩, ⟨0x1b0b18d83f81f803b,11,0x6900af8106020805d80e180de0396039409180e2⟩, ⟨0x9601c40ca03c01800b4054005,4,0x1e001c01f00ba⟩, ⟨0x1a16cf4896016202c,5,0x8802020610097003b⟩, ⟨0x2580a001fc0e204101e00c005e020,3,0x68c0268041⟩, ⟨0x6d93616064,9,0x10300b4016c069815802ba072c0ad8157⟩, ⟨0x36c9b0b,3,0x34011a01cb⟩, ⟨0x4b815c06b01f00c005e00e,3,0x5006d00d9⟩, ⟨0x1b94db38ba80f8072,6,0x86017600c807ac0b0015f⟩, ⟨0x12c07882c410207101e00b405400c,4,0x22018008080bf⟩, ⟨0x3729addd378c2c5e60da,16,0x24605d8088010c00c8038c07080dd02c0057c0ee020602ac05480a8014e⟩, ⟨0x6c8c644072,9,0x1a8014c05680e301100210041803200aa⟩, ⟨0x6d9b647af5,5,0x1d60378057005580aa⟩, ⟨0x6d43646073,4,0x32002980ad00aa⟩, ⟨0x6e535ea30b,12,0x2ec048c0cf018f0478037c06d823a02c0057c11d8156⟩, ⟨0x3646073,9,0x1760246057c0cf018f015608f006f80db⟩, ⟨0xdca6c8f5ba0da,10,0xe501a9014c05680ae00ab02c008e811f00aa⟩, ⟨0xdeb81c409e0300178080018008,3,0x5b005e00cb⟩, ⟨0x12c08b04501f808003f41f20ec06e03541700b505881f00f0071,14,0x37806600da0188052012200ea01d80b380bf039806340e68079⟩, ⟨0x6c8b617a9cd368bcc2000f907a03a01b80b805881e00e2051,12,0x142026804c806600b002040b98168019c033407980f4⟩, ⟨0x66eb31a03b,3,0x67006280c3⟩, ⟨0x12807882c40e204101e00e005e02d014809001e00c,19,0x27404600900020011400a805d00bc002c00680bf039802e000d00a400ea040403a0102⟩, ⟨0x4a41e20b10388104078038016809004000c,12,0xc000b400800910118027804e808a011202fc0e60101⟩, ⟨0x7882b00e206901e00c005a0240100038018008,6,0x4f808d02d6004002a805d⟩]
def os : List (Nat × Nat) := [(479,0x34800b405880e406a019), (480,0xd20e6e0180040), (481,0xd208bcc180040), (482,0x6e575ea2f2), (483,0xd7a8c8c6142f2), (484,0x1bc1d85e9bc614073), (485,0x1bc1d7ae9bc6142f2), (486,0xd91ebd75ba2f2), (487,0x3781b0bd6e8c886140da), (488,0x1bc0d85eb7464430a), (489,0x6bd74de2f2), (490,0x6f045d40f3), (491,0x6f046442ea), (492,0xc285d4073), (493,0xc285d40f3), (494,0xd378c281e403b), (495,0x5e42d2), (496,0x198c179024811400a), (497,0x3374043), (498,0xb405880e406a019), (499,0x5b22d306002d0080034), (500,0x33742f216c8b4c168034), (501,0x69c34862f3), (502,0x34299e70a003c416207f02080f804001d), (503,0xdbf6ce74299e712c05001d40b103f810404001d), (504,0x6e575eba14cf3e6e04b00b805b82d016207802080d803c019), (505,0xdbf6d9c162070), (506,0x1a14cf3896016202c), (507,0x36fdb390a003a816207d02080f805a020), (508,0x66e85b22d305a02c4072019), (509,0x33742d905a02c4072019), (510,0xb60162028), (511,0xd20e6e8180040), (512,0xdebeb2b53a31412e09601fa0f906e02d01620a203880f005a02400a0030010005), (513,0xd7a8c6c628071034816808a029), (514,0x1a12cf2896016202c), (515,0x1bc1dbf6ce7595a6f18b0c506082f307e83e41700b705882a012c08703c016808a02f0148090010005), (516,0x6e57673acad37e84b3ca3141820bcc4b00b805b82c412c08703c016805202000e8050010005), (517,0x37ae0f005701fc0e206801800bc054026), (518,0x36cdb23d6ee9bc6160da), (519,0xdcae84b3ca0f005702040e206c03400f4060026), (520,0x6e574dfa12cf28c2c5e60f907803081620a9051024811407103280e405a029), (521,0x3783b7edb3ec934de30b17989904b00f005882000d806803280e405e0270120064010005), (522,0xdca83c015c0ad04081c40d806801e80c005e02d), (523,0x6e576cfa6fd0967946162f313203d81e00c2058828810e06501c80b4052019), (524,0xd09679416202c), (525,0x372bb67d37e84b3ca30b17989901e00c205b82c414408703280e4052019), (526,0x34259e512c04a016206803380a4048008), (527,0x6e574259e507802b815807103701b00d0030016809804800c), (528,0x6e576cfaf6d37e84b3ca2f307c83dc1e00e807282dc1620ae05602900d0067032009804800c), (529,0x1fa0f907b03b01d00e506683101700b105201e00c804c), (530,0x372bb67d37e84b3ca30b17989901e00c205b82c414408702d00e4052019), (531,0x19ba05a02c4072019), (532,0x19bb06002d0080034), (533,0x19bb1790b64168034), (534,0x5a02c4072019), (535,0x6e575ea2d2), (536,0x1b94d91eb74644023), (537,0x6bd46440a3), (538,0x1af5d6ee6f06442d2), (539,0x1b66d7a8c8c0cc023), (540,0xda86bd46460a3), (541,0xd7aeb773782d2), (542,0x66f331e2ea), (543,0xd6e8ba814609d), (544,0xd6e8ba814609f), (545,0xda86c2c14606b), (546,0xd6e8ba814601f), (547,0x1addd3766f05d42d91690b0c576004), (548,0x1addcde0ba85740a3), (549,0x1addcde0ba85a42ba), (550,0xb08046004), (551,0xd6ee9bb3782ea16c8b48576004), (552,0x6b774dd9bc1750b645a42bb), (553,0x66ec5e62d9), (554,0xda868fc6162f30730390174073), (555,0x1a3f1910bcc1e40ea07303901b40ba), (556,0x66eb31a05b), (557,0x1798b645a60a3), (558,0x1b65d6e8c681b403b), (559,0x6d941d603b), (560,0x1b0b18d83f81f803b), (561,0x9601c40ca03c01800b4054005), (562,0x1a16cf4896016202c), (563,0x2580a001fc0e204101e00c005e020), (564,0x6d93616064), (565,0x36c9b0b), (566,0x4b815c06b01f00c005e00e), (567,0x1b94db38ba80f8072), (568,0x12c07882c410207101e00b405400c), (569,0x3729addd378c2c5e60da), (570,0x6c8c644072), (571,0x6d9b647af5), (572,0x6d43646073), (573,0x6e535ea30b), (574,0x3646073), (575,0xdca6c8f5ba0da), (576,0xdeb81c409e0300178080018008), (577,0x12c08b04501f808003f41f20ec06e03541700b505881f00f0071), (578,0x6c8b617a9cd368bcc2000f907a03a01b80b805881e00e2051), (579,0x66eb31a03b), (580,0x12807882c40e204101e00e005e02d014809001e00c), (581,0x4a41e20b10388104078038016809004000c), (582,0x7882b00e206901e00c005a0240100038018008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 479 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<8 then (if page<4 then (if page<2 then (if page<1 then 0x1968cac6523261908c3c61030117c8bdc5d02e71648b185822b714209944c6255129892448624011f88f847a1f00f707b43d81eb0f507a43d01e70f2878c30417f0b0845c22c10208084001b20d806a032c14a0a305101f80e006d03481a00ce065030817c0ae049 else 0x3ef9f50f9079f3ce9e6cf287873bc1dc0edc75a3919c68e2a71137b9bccdc864131f98d8c685ea2f4179cbcc5cf2e19700b7a5a82ce9660b285892c39608a8254028e13a49a64aa2549238914467227905c80e4061e98da46c43601af8d786b83511a78d3469433c) else (if page<3 then 0x6c73629b02d7b6bcb5c1aded676b2352da94d486a33515a84d416a034f9a76d33695b489a30d0f67ab009630b175892c45620b0e5862c29612aee576abb1560aae53fa9cd4e4a3c4cba44921c90d472a3791b88d9468233119686b42da12d09482c4081ffcff47f7 else 0x7503a7dcfae7873bb9d5ce8e7373939c5ce0e6a7343999cc6e5f71f38f1c74e3771b38d5c5ce28712388dc3ae1b70d3865c30e1770b3855c28e137093831c14df76f837b1bd6de96f4379dbcade46f1b779bbaddb6ec36f5b74da36d0b671b36d986cbb659b2ad94)) else (if page<6 then (if page<5 then 0x86a434e1a50d0867c33a19b0c5862430e1850c185f42f616f037819c0ba05102280e40660190098044006000fef7dbbed1ed6f657b1bd7deb8f547a9bd3de9af4b77c3bcdde4ef17783bbdddceed7763baddd4ee97743b29d90ec6762bb0dd82ebf75eba95d46ea1 else 0x915c88a44322090fc87a43b21c90d483a41b208902c80a4032008ffc7aa39d1c08df46ca3571aa8ccc62230f1748a6c52625b126892c48223f11e88ec45e22b112888c432213108882c4121ff0fe87d43e21ef0f5879c3c21dd0ea87443921c10de86e436a1b30d8) else (if page<7 then 0x9fb4fce7e53ef9f64f0674334199c4cd266732b9944c9a63130e986cc32617308982cc0a6032ff97e4bee5f52f49724b6658d2c5960cafe56b2ad954ca8253f2979494a4650f28694049fa4fb27793b49ce4e5270937c9ba4d7264931c96e49f24091fc8f647122d else 0x51468a144ba24d12288f440a1f50f687943ba1d50e6871437a1b50d2867432a15d06a833415a0a504682140ca04d0128053f7))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg128 : ∀ k : Fin 46, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 174) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg174 : ∀ k : Fin 64, 3390 ≤ seedRef (174+k.val) ∧ seedRef (174+k.val) < 3790 ∧ seedMask (174+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (174+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg238 : ∀ k : Fin 29, 3390 ≤ seedRef (238+k.val) ∧ seedRef (238+k.val) < 3790 ∧ seedMask (238+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (238+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 174 ≤ i) (hi : i < 267) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  by_cases hh238 : i<238
  · have h := origin1Pg174 ⟨i-174,by omega⟩
    rw [show 174+(i-174)=i by omega] at h
    exact h
  · have h := origin1Pg238 ⟨i-238,by omega⟩
    rw [show 238+(i-238)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 3390+(i-3390)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-3390) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg267 : ∀ k : Fin 38, 3790 ≤ seedRef (267+k.val) ∧ seedRef (267+k.val) < 4190 ∧ seedMask (267+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (267+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 267 ≤ i) (hi : i < 305) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg267 ⟨i-267,by omega⟩
  rw [show 267+(i-267)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 3790+(i-3790)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-3790) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg305 : ∀ k : Fin 62, 4190 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 4590 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (305+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 367) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  have h := origin3Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg367 : ∀ k : Fin 53, 4590 ≤ seedRef (367+k.val) ∧ seedRef (367+k.val) < 4839 ∧ seedMask (367+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (367+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 367 ≤ i) (hi : i < 420) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg367 ⟨i-367,by omega⟩
  rw [show 367+(i-367)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg420 : ∀ k : Fin 21, 4839 ≤ seedRef (420+k.val) ∧ seedRef (420+k.val) < 4976 ∧ seedMask (420+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (420+k.val)-4839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 420 ≤ i) (hi : i < 441) : 4839 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4839) := by
  have h := origin5Pg420 ⟨i-420,by omega⟩
  rw [show 420+(i-420)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4839 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4839) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4839+(i-4839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg441 : ∀ k : Fin 1, 5013 ≤ seedRef (441+k.val) ∧ seedRef (441+k.val) < 5054 ∧ seedMask (441+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (441+k.val)-5013) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 441 ≤ i) (hi : i < 442) : 5013 ≤ seedRef (i) ∧ seedRef (i) < 5054 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-5013) := by
  have h := origin7Pg441 ⟨i-441,by omega⟩
  rw [show 441+(i-441)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5013 ≤ i) (hi : i < 5054) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-5013) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5013+(i-5013)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-5013) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg442 : ∀ k : Fin 1, 5054 ≤ seedRef (442+k.val) ∧ seedRef (442+k.val) < 5096 ∧ seedMask (442+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (442+k.val)-5054) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 442 ≤ i) (hi : i < 443) : 5054 ≤ seedRef (i) ∧ seedRef (i) < 5096 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-5054) := by
  have h := origin8Pg442 ⟨i-442,by omega⟩
  rw [show 442+(i-442)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5054 ≤ i) (hi : i < 5096) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-5054) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5054+(i-5054)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-5054) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg443 : ∀ k : Fin 36, 5096 ≤ seedRef (443+k.val) ∧ seedRef (443+k.val) < 5202 ∧ seedMask (443+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (443+k.val)-5096) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 443 ≤ i) (hi : i < 479) : 5096 ≤ seedRef (i) ∧ seedRef (i) < 5202 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5096) := by
  have h := origin9Pg443 ⟨i-443,by omega⟩
  rw [show 443+(i-443)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5096 ≤ i) (hi : i < 5202) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5096) := by
  simpa only [show 5096+(i-5096)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5096) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5202, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs367 : i < 367
  · by_cases hs267 : i < 267
    · by_cases hs174 : i < 174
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
    · by_cases hs305 : i < 305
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
  · by_cases hs441 : i < 441
    · by_cases hs420 : i < 420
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
    · by_cases hs442 : i < 442
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs443 : i < 443
        · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin8Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 104 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 40, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<104) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<104) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10]
  by_cases h : i<5202
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5202 < 104 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5202) hj
    change Sat f (wantedMask (i-5202))
    rw [q]
    exact outGood f good _ hj
