import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xe806402a005, 0x1680a404a005, 0x26812408a005, 0x2a812408a005, 0x32812408a005, 0x32813408a005, 0x32815408a005, 0x1780a404e007, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0xa403200d0058028012408c008, 0xae811400a, 0x9602b00d803001680a804800c, 0x9602b00d803c01800b404800c, 0x9701b807c03001780a804c00e, 0x9702b80dc03e01800bc04c00e, 0xa703380dc05e028013c09400e, 0x1780ac04e00f, 0x4c80e4032015, 0x492018, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x4c8164072019, 0x308164092019, 0x3c8164092019, 0xb3013801c, 0x2080f405a01d, 0x3f810407e01f, 0xa0030010004101f00e0060020, 0xb003800c205e02e01600a0020, 0xb0038010006102f01600a0020, 0xb48144022, 0x3280b4052025, 0x1c80dc052027, 0xd402e01600a90530290110028, 0xb60150028, 0x4b2028, 0x3881a4092029, 0x3881a40ca029, 0x3881a40ce029, 0x4ba02c, 0x3881b40ca02d, 0xd703b81600af055029811c02e, 0xd703b817c0b005782a811c02e, 0x4be02e, 0x3f810407e02f, 0x3881bc09e02f, 0x3f81c40de02f, 0xb802000e206e03601a00a0030, 0xb803c010007103601a00a0030, 0xb803c010007103701b00a0030, 0xb803c010007103701b00d0030, 0xdb02f81700b7059029812c036, 0xba817403a, 0xdf03f81800bf05d02d813c03e, 0x4081fc0e2041, 0xbc8184042, 0x33815c092047, 0xe403a01a00c90630310110048, 0x3881a40ca049, 0xe503a81b40cc065830811404a, 0xe603b01b80d0066831011804c, 0xe603b01b80d0066832811804c, 0x9f019a04d, 0xe703b81a00cf065031811c04e, 0xe703b81bc0d0067831811c04e, 0xbf819c04e, 0x4fe04e, 0x3f81c40de04f, 0x9f819e04f, 0x7881c40d2051, 0x7881c40da051, 0x7881c40de051, 0xea03d01b80d806a8310128054, 0xc101a8054, 0xc281b405a, 0xc501c8064, 0xc581cc066, 0x7882040e2069, 0xc681d406a, 0x542070, 0x7883a4162071, 0x7883b4162071, 0x7883bc162071, 0x8083c4162071, 0xc881e4072, 0xfc04001f20f607a03a0170078, 0x4f826412e087, 0x5782a414e087, 0x5b82bc14e087, 0x7382dc14e087, 0x67832418e087, 0x73833c18e087, 0xd603b01780b005682a814808c, 0xe603b01b80d0066832818808c, 0x6a82d4132095, 0x6a82d413a095, 0x5b827c132097, 0x492098, 0x7c82e416a099, 0x6c835c1aa099, 0x70837419a09d, 0x6f835c19e09f, 0x70837c19e09f, 0x7f837c19e09f, 0x5a82b41520a5, 0x5b82bc1520a7, 0x4b20a8, 0x4ba0ac, 0x7e83d41aa0b5, 0x7e83d41ca0b5, 0x7e83e41ea0b5, 0x7c83dc1ce0b7, 0x4fa0cc, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7e83841ba0d5, 0x5420f0, 0x408129, 0x410129, 0x414129, 0x428129, 0x37ae129, 0x40c12d, 0x41812d, 0x37ae12d, 0x37ae12f, 0x410149, 0x424149, 0x37ae149, 0x40414b, 0x40414f, 0x410161, 0x418161, 0x37ae161, 0x430171, 0x37ae171, 0x4381a9, 0x4381ad, 0x4581ad, 0x4341af, 0x4401af, 0x4581af, 0x4441b7, 0x4341bf, 0x4401bf, 0x4581bf, 0x4541c5, 0x4381c9, 0x4401c9, 0x4341cb, 0x4481cb, 0x4601cb, 0x43c1cd, 0x4481cd, 0x44c1cd, 0x4541cd, 0x4601cd, 0x4341cf, 0x4481cf, 0x4541cf, 0x4601cf, 0x4501d5, 0x4401f9, 0x40a203, 0x412207, 0x41a20b, 0x42220f, 0x42a213, 0x432217, 0x43a21b, 0x44221f, 0x44a223, 0x452227, 0x45a22b, 0x46222f, 0x9704b0248, 0x15009f84f826412f09744b0248, 0x522258, 0x54227d, 0x54227f, 0x6d43672317, 0x34a9a3f, 0x35b9ac7, 0x3671b23, 0x36cdb51, 0x37adbc1, 0xe005, 0x46007, 0x7401a005, 0xb403a00d, 0xbc01e007, 0x13c05e00f, 0xa200f, 0xa2009, 0xa2021, 0x142021, 0x162031, 0x1a2051, 0x3e01d, 0x7601d, 0xb601d, 0x13a01d, 0x10404201f, 0x8403a019, 0x104042019, 0x1c4082031, 0x1c40a204f, 0x1c40a204d, 0x1c40a2049, 0x1c40c2051, 0xce065, 0xe6065, 0xca043, 0xe606b, 0x1ce067, 0x1a40ca045, 0xfa06b, 0xfe06b, 0x1fe07f, 0x2040fe05f, 0x1fc0de03f, 0x146087, 0x2a4112087, 0x324112087, 0x324152089, 0x11a08b, 0x11e08b, 0x2b413a08d, 0x33415a08d, 0x2bc11e087, 0x33c15e08f, 0x11e08d, 0x16208f, 0x16208d, 0x162089, 0x1620a1, 0x1a20b1, 0x13a093, 0x13a08b, 0x13e093, 0x13e08b, 0x17609f, 0x1b60bb, 0x38414209d, 0x14e0a3, 0x1660a3, 0x3c41620af, 0x3c41620ad, 0x3c41620a9, 0x3841a20cf, 0x3841a20cd, 0x1ce0e5, 0x1d60e5, 0x1ca0a3, 0x1e60e7, 0x1ce0a3, 0x1d60c3, 0x1d60a3, 0x1e60a3, 0x1da0eb, 0x1de0eb, 0x1d60cb, 0x1d60ab, 0x1fe0fd, 0x1fa0eb, 0x1fa0bb, 0x1fe0eb, 0x1fe0bb, 0x1e60bb, 0x1d60bb, 0x7101c80d40640314184044, 0x12a015, 0x13e01f, 0x14e027, 0x172039, 0x17a03d, 0x17e03f, 0x18a045, 0x18e047, 0x192049, 0x19604b, 0x1b2059, 0x1ba05d, 0x1be05f, 0x69533ca2eb, 0x6bdb592305, 0x6c935ee30b, 0xd09679415c02e, 0xd7a6b741ac056, 0x6e541f0078, 0x337198d, 0x337598f, 0x33cd9bb, 0xcf466e45b22d3, 0x33d19bd, 0x67a33762d3, 0x34259e7, 0xd0a679c15c02e, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x6a6b4da2f3, 0x358da9b, 0x6b235362ff, 0x3591a9d, 0xd646a6c19804c, 0x35e9ac9, 0x6bd358e305, 0x6c2b5ba30b, 0x6c8b5ea30b, 0x366db0b, 0x6ce3616315, 0x36a1b25, 0x6d43646315, 0x6d9b67231b, 0xdb36cdc636317, 0x6e4b6ca323, 0x6e536ce323, 0xdeb6e4c1fc07e, 0x3781b95, 0xde06e4c1f0078, 0x43c0c20510248114086, 0x4540c20510248114086, 0x117031814c096047022010e006, 0x8a81a00b00500238118088, 0x11403701780a004e825011801c, 0x11503701780a004e825011801c, 0x112037817c0a004f825811c01e, 0x11803d81dc0e8073831814c066, 0x10f04001fa0f4076037017807c, 0x1a9cd368bcc190048, 0x81808802400a0030010005, 0x82808802400a0030010005, 0x6f5c08802400a0030010005, 0x8100a00300100038018008, 0x8200a00300100038018008, 0x8300a00300100038018008, 0x8380a00300100038018008, 0x8580a00300100038018008, 0x6f5c0a00300100038018008, 0x8080fc07c03901a80b403a, 0x8400fc07c03901a80b403a, 0xd1f6794168034, 0xd916c2c1c0060, 0x1b24d7a8c2c1c0060, 0x6e541f807c, 0xde06e4c1f807c, 0xd1f679416c036, 0xd366954180040, 0xd376904180040, 0x1a6ed1f8bac180040, 0x960182041, 0xa801e20b1, 0xa804b8258, 0x33702cd, 0xcc60aec124086, 0x2fe0e703c41dc0e706f023810e04e, 0x36a20ff, 0xc58628073, 0x2d8094039c14e0870340194060008, 0x12c04a00d006501800a404c005, 0x1b66d858c6c0cc064, 0x33c8022, 0xcdd663403c01c, 0x679b3742d304e021804401e, 0xd0904b015807d038809003a005, 0x66e0124004, 0x4440e806c03401920c6061028812408a, 0x29406a02d0130096005, 0x19e6cdd0278138022, 0x7602f01700b005682a81520a60520230110028, 0xda86c2c6440eb, 0x1910c586280e6, 0xd6e8c681e60da, 0xcc7007400c004, 0x337400b, 0x3374023, 0x67981b6022, 0x66e003c01c, 0x37adb67, 0x3b01a00bc05802b41540a40500238118088, 0x9402a00f206801680a4032005, 0x6798144004, 0x6d441fc0ea, 0xdeb6e4c1fc0fc, 0x35e9ac706b03500b2019, 0x1820b1, 0x33cc2d9, 0x6bd41b40a3, 0x5e42d2, 0x1a14cf3896016202c, 0xb60162028, 0xd09679416202c, 0x66f331e2ea, 0x36c9b0b, 0x6e535ea30b, 0xdca6c8f5ba0da, 0xdeb81c409e0300178080018008, 0x6c8b617a9cd368bcc2000f907a03a01b80b805881e00e2051, 0x12807882c40e204101e00e005e02d014809001e00c, 0x4a41e20b10388104078038016809004000c, 0xf105602a00e203c01c00c005a029012008001c00c, 0xcc70074032009, 0x67985e401d, 0xdeb6b7417605a, 0x685b3762d9, 0x7882c406a01d, 0x331c12c09403c41580a803880e006002f01680a403a00f, 0xdebe6381e20ac05401c407003001780b405201d, 0x1bd7d7ae6381e20ac05401c406002f01680a403a00f, 0x29008003e41e80e807083701a00cf05c027c132078, 0xdeb6bd75ba05a, 0x1b0b07503981c80ae02800c005e0290100030010007, 0x1b66d8583a81cc0e4, 0x1a6f07882c408001d, 0x1a6e061830008001d, 0x1b6717503f81f80f2, 0x12805401c40ce03001780a4048008, 0x4b015806b01800b404800c, 0x33cf9ba07882c408001d, 0x1b66d368c2c5a412c09403a81580a803880c005e02d0148030010005]
def ts : List Step := [⟨0x19e707882c408001d,57,0x1a1020203fc01000bd02f406a003f007b0270066005c0132026206240c581290332069c0d2004c032c043c087010d021603d00c6803602c0058805b80bf025a0628095812a018c032406500f800a2059000980b100da03e403600fa025e04c0094012c025c05840d10186⟩, ⟨0x37ae0f1058810003a004,84,0x27a056c0c1806800d2052c0568090006a013408b00210086003c00401330092011c06981360340030000381880206040407f80f701ec05e80c100ea01da032009c00b8026404c40b0011e032e01300be80ca00f601fc0c88196017e033408a006202be00500ce0125024203e00c6012d00a20590063018b030e004c0b70162006c03cc0648186034405d40be0126019606a403180b100da03e403600fa⟩, ⟨0xdebed9f671b0bd6469b46082f312c04001e40e807202e016a0b105601f00f007102280bc05a0290100030010005,27,0x648039807002ae057409180110282012c09a800c00ac0018002802a02d8009c06a804d027602e4063013100f601f80008134⟩, ⟨0x36a20ea,2,0xc18169⟩, ⟨0x6f5f6cfb38d85eb234da30417989602000e805c02d41620ac05181f00f007102280bc05a0290100030010005,3,0x6ac08200ff⟩, ⟨0x6a734da2f30a4033c18e08703881a00b0008,5,0xa01a4053802e0118⟩, ⟨0x3645b0bd4e69b45e627c0b005202500ee07603a81b40cf06203081620a804f825810e071034016009c0290120080010006,26,0xf00d30238056c01f004000d0047401e811a00840104051009e013202c00a381ae0226002006300ea01d603b007700f2⟩, ⟨0x6f5c62e0f107502c408001d,104,0x2b6007c034011d0084027c0558095007601700a70026008e013c0d78170004006b40218133026804dc09b0139017202d809f80ea01d803b806400b400a6015402a0052034605680cd013a027002e0099013102c004780cb804c02fa032803d8082010e06440668114002e0058031015f002802f00b8811702a20658009019c024a048407c005102c8018c00980b100da01b007d0050034c00040d5018b030e01f805f818c025a058801b00f302ea032c0648186034405b80be0126035203e406301ac⟩, ⟨0x3617ac8d368bcc2c014809403c41d40e706d03101840b7058827c10e078033016009c0290120080010006,38,0xf8047009e056c0d78190024601a008e807102d0053005100b0028e01740218133026803a807600b400a60150029005102c802e0099013100c4018c058806d01f201b007d005b⟩, ⟨0x37ae0f107502c408001d,102,0xa680750158012c0520115000c015c006815c009a01c4038004801a604f40ae812302ae04e40c7819d023e04d80d881700040040407e804e0360048009e01ac0190014c02a8052034605680cd0138017004c80988160023c065c026017d019402080438191019a045000b801602be005005e017100fc069403d811702a200040cb01aa00240670092812101f0062c0c3805102c803180318013016201b407c806c01f402fc0c6012d02c400d80798175019603240c301a202dc05f009301a9⟩, ⟨0x3539a6d17985202500f1067832816209604381a00b004e0148090010006,15,0x2880580041028e044c0d70008018c03a807600ee01f401500288164⟩, ⟨0x1bd707882c408001d,82,0x55809f012a010401d805c029c00980d98043026604d009b018f02e00574010010a020e040c0d9011702a205c400080bc035401880af8014002e00480ce0191010401f803d80c601d403b007700c800a80148028816400c603340c58187032c049400980b100da03e403600fa009805f4065013102c004780cb812101f002fc0c6012d02c400d80798175019603240c301a202dc05f009301a9⟩, ⟨0x6f5b6160eb,8,0x28006100bb810c0214063805d017f⟩, ⟨0x1add1910c681d40da,4,0x1ae01580280179⟩, ⟨0x6d9b617add19103a81b4066,8,0xac040006a804e02da04fc0db013a⟩, ⟨0x5202500f1058821c0fa058027010003a006,75,0x45c0d78150010a009c05380a602da01f403e005002e2036805a005300a803340d180bf02fe06400a180bb026806d409c004c02fa000002c0063008604cc09b019f036802e009900ca0262058008f0197034a00040bd018c0316061c0cb0125002602c403680f900d804840968162006c03cc0ba80cb019206180d1016e02f804980d480f800a2059007d00c6⟩, ⟨0x29012807882c410e058027010003a006,82,0xa600710160057c0a20147004400240c0805d02d605b0013804e02da04fc02800db028404240af01b8028006dc0d280c601d403b002a005200a205900cb0013024203e009d018e017605fc0da8138009805f4000817a024a063009681620344062c0c3805800c602c403680f900d803e80218133026c067c0da00b8026403280988160023c00d80798175019603240b7017c024c06180cb81a9⟩, ⟨0x1b66d85eb234da31b1820bcc2580fd078833c16a0b104381f00cc0450168090018005,32,0x158053404b007300dc00ec08a804b026a0538006805d000c0014002002a009c05b406300ec01dc03e4029805500a401440b201310268045c09f813a⟩, ⟨0x6c8b61627c0e485801dc0ec075036819e0c6062030816209f038816009c020,23,0x78069811c02b600f80200068023a00f408d00420082026804f8097015802ac04b009501d403ac07700f2⟩, ⟨0x1a9cd368bcc3900e80630310162048,4,0x76053807600ee⟩, ⟨0xdb36c8b617af4d368bcc2c014809603f41e20ea06d030816a0b104f821c0f8058027011405a0290100030010005,54,0x5180ae00940270032803e024401cc030003a026a012c00500020006034808c81bc037601bc0d7004d005003500dd00eb01dc02d0029805400a401440b20063016201b403600fa017004dc0990134008604cc09b0131022e04ec09f0050034c000407c80c6⟩, ⟨0x14807882c410e058027010003a006,79,0x3600bc01b7028006100de80dc02b005a809d813e027e01400d30171010c053c03e00a7014c029403c807800ee06e4063005102c803340d1819602b4066805f813a031c05fc0cf8190028602ec0da81b4027002e0099013102c004780cb804c02fa03280000013016201b407c806c01f400040bd0125031804b40b1003601e605d406580c9030c06880b7017c024c062c0c381a9⟩, ⟨0x6d9b617add1910c6c1d40da,7,0x3600bc01b7027e04e809d813e⟩, ⟨0x1bc0dc9ec8b617ac8d4d8a402000fd07a03a01a00cf05a827c1320590248114032005,9,0x19e00c801d00a2013502b600640010018⟩, ⟨0xd7a6b1c1fa0f1075036819e0c906303101840b1051027c0b204e,32,0xe6061401f004000ce00f408d00420082028004d8098015a05cc07500eb01dc02d0029805400a401440b20013016201b407c806c01f403c4079011b⟩, ⟨0x2580f1058821c0b204e022810003a005,76,0xb807040a701c000de013406a01ba02bc05000df813b027c01400d30171018c03b8059805500a401440b2001300c602c403680f900d803e80d1815a033402fc0c7017f026e06400a180bb026806d409c004c02fa00040c6012d02c406880c5818701be010c0998136033e06d005c0132019404c40b0011e006c03cc0ba80cb019205b80be0126030c065c0d48117⟩, ⟨0xf1058821c0b204e022810003a005,72,0x2bc070406d005c00a005380b68140004c009c0db8009034a01e0053007c0384045c063005102c8068c0cb0125024203e00c700bb02fe04d00da8138009805f4000818c025a05880d1018b030e037c0218133026c067c0da00b8026403280988160023c00d80798175019603240b7017c024c06180cb81a9002e004c03180b100da03e403600fa⟩, ⟨0x7882c410e059027010003a005,46,0x2381540012066c03c007d014c029c0a781500386005c063005102c8018c0668196024a048407c00bf0000004c058806d01f201b007d0001031804b40b1003601e605d406580c9030c06880b7017c024c062c0c381a9⟩, ⟨0x3c4162087027010003a006,72,0x2bc05000dd01b700a006940d3017100f4053c03e00a9014c020404001be0388010c063005102c806580ad019a024203e005f818e017605fc09b8133026c067c0da81b4027002e0099013102c004780cb804c02fa03280000013016201b407c806c01f400040bd0125031804b40b1003601e605d406580c9030c06880b7017c024c062c0c381a9⟩, ⟨0xdb36c2f42427e07502b015007102780c005e02d0148074010005,44,0x2003740ba003102b20014015002701aa05b402801a602e2069403e008802a001e40420083014c02a805380a50150054c0ab015402a4055402300c1005e034006480ca019a02fc0000013016201b40360001⟩, ⟨0xdb36c2c1d40a3,3,0x68408080ff⟩, ⟨0x7882c408001d,51,0x7140e300bc02e0060801001c7036a05fc0da0138017004c8090818c026204b40b00162023c00d8079804c02ea05f40b70196031605f00928197030e04980d481a2018c061806400c90194032c07c0051016a059000980b100da03e403600fa⟩, ⟨0x3c416202f01680a403a005,18,0xc981950328000400d80c600a2059006680be002a004c058806d01f201b007d01c8⟩, ⟨0x36cdb0bd6e8c881d40da,2,0xdf81b6⟩, ⟨0x5fc1ae0a003b81800b005782a8100071028810407002e,8,0x5803a008b0043003a034006200cf⟩, ⟨0x3539a6d17f0bcc2e014007803b81d80e106683001780b005782b41540a905201fc0e206c032810407002e,21,0x18001c403a0062814e0086007401e004501bc00c801981cb011a02ac045805e01f803980678038⟩, ⟨0x3591a9b13209784b01700a003c019807f03881b0082038,16,0x2602c80670044003a011406f003301a204d403900cf0070058c0b28076⟩, ⟨0x3539a6d17f0bcc2e014007803b81d80e106683001780b505802bc15a0aa05481fc0e206c032810407002e,2,0xe6006a⟩, ⟨0xa0030010007f02080e006001f,3,0x7400e00cc⟩, ⟨0xd6469b74299e717989904b01700a003c01dc0ec07082f016a0b005502a40fe071032810407002e,13,0x1ce039a04ac0168134026604c40b1806d005400a40b28076⟩, ⟨0xd6469b74299e71798b4c4c81700a003c01dc0ec07082f016a0b005501fc0e206502080e005001c,19,0x31000e8033005c00c00e80024024e05f80e7812c019e00e00b1802a005205940128076⟩, ⟨0x3ac1920bc05c02d41600ad0548298118028,5,0x17601c401a80828108⟩, ⟨0xdebeb234db9e816983c01d60e105e02e016a0b004001fc0e206501f00c005e02a014009003800c,44,0x29202b8088809c02a200fc0b9006601ea03bc00d0166024e00900e900e6022604d40a7000e01b2034406900c70186030801a003300600414083807f011204d0098803901ac0408036802a005205940128076⟩, ⟨0x22c07583001600af04f021c07c02e,11,0xdc02d002c0056024c04781060210043008780e7⟩, ⟨0x4540eb07083341780b5058027411c08c0438194038005,17,0x110000a0184070805f007e05280a4006601f803f80810105020e03d404a009d⟩, ⟨0x6b234db9b80b803c01d60e106002f016a0b005782b410007f03881b00ca03e01800b803800a,35,0x10402e00fb029c010c01e0045006400cc068813503aa028405781d401ce059c005817201ca03c00778112003405f80b30124020c041c09a0133026200e406b0102⟩, ⟨0x1d60b805802bc1520a4047021c05c028,9,0xab01140234011802b00b203800830108⟩, ⟨0x7583001780b005782b41520a4047022c07c02e,16,0x6e01ac016002b01220234055808b00bc03c80718105020c0420086010f⟩, ⟨0xcdd03ac1800bc05c02c015e0ad054829012408e01f00b805001c,21,0x3700d60448016002b02de024804701670158002c0a281d803ae0408081810602100430087817b⟩, ⟨0x66e81d60c005e02e01600af05682a414809201f00b805001c,12,0x11802bc02f014601ce03a407201d90204040c0828108⟩]
def os : List (Nat × Nat) := [(425,0x19e707882c408001d), (426,0x37ae0f1058810003a004), (427,0xdebed9f671b0bd6469b46082f312c04001e40e807202e016a0b105601f00f007102280bc05a0290100030010005), (428,0x36a20ea), (429,0x6f5f6cfb38d85eb234da30417989602000e805c02d41620ac05181f00f007102280bc05a0290100030010005), (430,0x6a734da2f30a4033c18e08703881a00b0008), (431,0x3645b0bd4e69b45e627c0b005202500ee07603a81b40cf06203081620a804f825810e071034016009c0290120080010006), (432,0x6f5c62e0f107502c408001d), (433,0x3617ac8d368bcc2c014809403c41d40e706d03101840b7058827c10e078033016009c0290120080010006), (434,0x37ae0f107502c408001d), (435,0x3539a6d17985202500f1067832816209604381a00b004e0148090010006), (436,0x1bd707882c408001d), (437,0x6f5b6160eb), (438,0x1add1910c681d40da), (439,0x6d9b617add19103a81b4066), (440,0x5202500f1058821c0fa058027010003a006), (441,0x29012807882c410e058027010003a006), (442,0x1b66d85eb234da31b1820bcc2580fd078833c16a0b104381f00cc0450168090018005), (443,0x6c8b61627c0e485801dc0ec075036819e0c6062030816209f038816009c020), (444,0x1a9cd368bcc3900e80630310162048), (445,0xdb36c8b617af4d368bcc2c014809603f41e20ea06d030816a0b104f821c0f8058027011405a0290100030010005), (446,0x14807882c410e058027010003a006), (447,0x6d9b617add1910c6c1d40da), (448,0x1bc0dc9ec8b617ac8d4d8a402000fd07a03a01a00cf05a827c1320590248114032005), (449,0xd7a6b1c1fa0f1075036819e0c906303101840b1051027c0b204e), (450,0x2580f1058821c0b204e022810003a005), (451,0xf1058821c0b204e022810003a005), (452,0x7882c410e059027010003a005), (453,0x3c4162087027010003a006), (454,0xdb36c2f42427e07502b015007102780c005e02d0148074010005), (455,0xdb36c2c1d40a3), (456,0x7882c408001d), (457,0x3c416202f01680a403a005), (458,0x36cdb0bd6e8c881d40da), (459,0x5fc1ae0a003b81800b005782a8100071028810407002e), (460,0x3539a6d17f0bcc2e014007803b81d80e106683001780b005782b41540a905201fc0e206c032810407002e), (461,0x3591a9b13209784b01700a003c019807f03881b0082038), (462,0x3539a6d17f0bcc2e014007803b81d80e106683001780b505802bc15a0aa05481fc0e206c032810407002e), (463,0xa0030010007f02080e006001f), (464,0xd6469b74299e717989904b01700a003c01dc0ec07082f016a0b005502a40fe071032810407002e), (465,0xd6469b74299e71798b4c4c81700a003c01dc0ec07082f016a0b005501fc0e206502080e005001c), (466,0x3ac1920bc05c02d41600ad0548298118028), (467,0xdebeb234db9e816983c01d60e105e02e016a0b004001fc0e206501f00c005e02a014009003800c), (468,0x22c07583001600af04f021c07c02e), (469,0x4540eb07083341780b5058027411c08c0438194038005), (470,0x6b234db9b80b803c01d60e106002f016a0b005782b410007f03881b00ca03e01800b803800a), (471,0x1d60b805802bc1520a4047021c05c028), (472,0x7583001780b005782b41520a4047022c07c02e), (473,0xcdd03ac1800bc05c02c015e0ad054829012408e01f00b805001c), (474,0x66e81d60c005e02e01600af05682a414809201f00b805001c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 425 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x24592288f6475233913c82e4071f58f4c7403621b08d7c6ba3511a68d2868e3441a10cac6422f917b8bd45d02e71708b0c534284134899c4c825911f88f43ec1f50f907a83d21e80f1860822a10808083f81b00d606582ac14a0a304681c00de06d03601ac0ca05f else (if page<2 then 0x472a3791b48d946823391988cb46521ad052808403a010f3a7943c99e44edc75a3a41cd4e4071f38f1c44dea6ec3721b18d646ac32f9978c8a63f31f18f0c726332f5173cb865c22e09700b7a59d2cc161cb0451c27493989b04d626993049664aa25492989484a0 else 0x6b935bda8ad3e69db4ada44d0f67ab009696b4a594ac6162eb135892c45620b0f5872c35618b0b5852c25610aeb549aa1950aa83540aa014fea7e53ea9f14f4a7753aa9c14dea6752da9614aea4851b28cd464a30516288132e9964b4a5952c8934493a499248921)) else (if page<5 then (if page<4 then 0x760baf9d7aeb4758ba95d46ea074eba6dd2ce7d73bb9d9ceae72738b9a9cd0e66731b97dcb8e5b72bb955ca6e50727b939c96e4a71bb8cdc5ae2070bb84dbeedf36f63799bcade36ef3775bb6dd86e636f5b74db86d1b661b2ed946c7b639b1ad8a6c43605af6d77 else 0x890447a22f115889444621910988344122010fe87dc3ea1eb0ee87443921c10dc86cc3621a70d186843361830bd814407a03300c804bffdebaf5c7ad3d59eaaf547a9bd45ea0f4f7a5bd25e8ef4377a3bc9de0eee7763ba9dd0ee37713b85dc0eca7643b1dd8aec3) else (if page<6 then 0x9a34d066713289934c566032ff97ecbde5e52e596ccb165712b3956ca7e52528193cc9de4ed274937c99248123f912488643f21e90cc83a41b208902c8023dd1eb8e046fe37b1bc8ddc6ea3651ae8d6c6aa32f18f8ba45c22df1648a7451e28912f896c4aa24d122 else 0x1531a9854bea5d52da9654aea55529a8cd442a014f8a7bd3da9d94e2a6fd3529754b8a5bd2d69674b2a5852a292347fa38d1b68c5437a1a50ca863426a08d00a7ff3b8))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg128 : ∀ k : Fin 60, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 188) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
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
theorem origin1Pg188 : ∀ k : Fin 64, 3390 ≤ seedRef (188+k.val) ∧ seedRef (188+k.val) < 3790 ∧ seedMask (188+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (188+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg252 : ∀ k : Fin 9, 3390 ≤ seedRef (252+k.val) ∧ seedRef (252+k.val) < 3790 ∧ seedMask (252+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (252+k.val)-3390) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 188 ≤ i) (hi : i < 261) : 3390 ≤ seedRef (i) ∧ seedRef (i) < 3790 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-3390) := by
  by_cases hh252 : i<252
  · have h := origin1Pg188 ⟨i-188,by omega⟩
    rw [show 188+(i-188)=i by omega] at h
    exact h
  · have h := origin1Pg252 ⟨i-252,by omega⟩
    rw [show 252+(i-252)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3390 ≤ i) (hi : i < 3790) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-3390) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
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
theorem origin2Pg261 : ∀ k : Fin 31, 3790 ≤ seedRef (261+k.val) ∧ seedRef (261+k.val) < 4190 ∧ seedMask (261+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (261+k.val)-3790) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 261 ≤ i) (hi : i < 292) : 3790 ≤ seedRef (i) ∧ seedRef (i) < 4190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-3790) := by
  have h := origin2Pg261 ⟨i-261,by omega⟩
  rw [show 261+(i-261)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 3790 ≤ i) (hi : i < 4190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-3790) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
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
theorem origin3Pg292 : ∀ k : Fin 53, 4190 ≤ seedRef (292+k.val) ∧ seedRef (292+k.val) < 4590 ∧ seedMask (292+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (292+k.val)-4190) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 292 ≤ i) (hi : i < 345) : 4190 ≤ seedRef (i) ∧ seedRef (i) < 4590 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4190) := by
  have h := origin3Pg292 ⟨i-292,by omega⟩
  rw [show 292+(i-292)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4190 ≤ i) (hi : i < 4590) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh3) (i-4190) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4190+(i-4190)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt3 (i-4190) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg345 : ∀ k : Fin 28, 4590 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 4839 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (345+k.val)-4590) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 373) : 4590 ≤ seedRef (i) ∧ seedRef (i) < 4839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4590) := by
  have h := origin4Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4590 ≤ i) (hi : i < 4839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4590) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4590+(i-4590)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4590) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg373 : ∀ k : Fin 11, 4839 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 4976 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (373+k.val)-4839) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 384) : 4839 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4839) := by
  have h := origin5Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4839 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4839) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4839+(i-4839)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4839) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg384 : ∀ k : Fin 1, 5013 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 5054 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (384+k.val)-5013) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 384 ≤ i) (hi : i < 385) : 5013 ≤ seedRef (i) ∧ seedRef (i) < 5054 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-5013) := by
  have h := origin7Pg384 ⟨i-384,by omega⟩
  rw [show 384+(i-384)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5013 ≤ i) (hi : i < 5054) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-5013) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5013+(i-5013)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-5013) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg385 : ∀ k : Fin 8, 5096 ≤ seedRef (385+k.val) ∧ seedRef (385+k.val) < 5202 ∧ seedMask (385+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (385+k.val)-5096) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 385 ≤ i) (hi : i < 393) : 5096 ≤ seedRef (i) ∧ seedRef (i) < 5202 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5096) := by
  have h := origin9Pg385 ⟨i-385,by omega⟩
  rw [show 385+(i-385)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5096 ≤ i) (hi : i < 5202) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5096) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5096+(i-5096)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5096) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg393 : ∀ k : Fin 12, 5202 ≤ seedRef (393+k.val) ∧ seedRef (393+k.val) < 5306 ∧ seedMask (393+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (393+k.val)-5202) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 393 ≤ i) (hi : i < 405) : 5202 ≤ seedRef (i) ∧ seedRef (i) < 5306 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5202) := by
  have h := origin10Pg393 ⟨i-393,by omega⟩
  rw [show 393+(i-393)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5202 ≤ i) (hi : i < 5306) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-5202) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5202+(i-5202)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-5202) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg405 : ∀ k : Fin 8, 5306 ≤ seedRef (405+k.val) ∧ seedRef (405+k.val) < 5369 ∧ seedMask (405+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (405+k.val)-5306) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 405 ≤ i) (hi : i < 413) : 5306 ≤ seedRef (i) ∧ seedRef (i) < 5369 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-5306) := by
  have h := origin11Pg405 ⟨i-405,by omega⟩
  rw [show 405+(i-405)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5306 ≤ i) (hi : i < 5369) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (i-5306) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited12 i (by omega)]
  simpa only [show 5306+(i-5306)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt11 (i-5306) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg413 : ∀ k : Fin 12, 5369 ≤ seedRef (413+k.val) ∧ seedRef (413+k.val) < 5426 ∧ seedMask (413+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (413+k.val)-5369) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 413 ≤ i) (hi : i < 425) : 5369 ≤ seedRef (i) ∧ seedRef (i) < 5426 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (seedRef (i)-5369) := by
  have h := origin12Pg413 ⟨i-413,by omega⟩
  rw [show 413+(i-413)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5369 ≤ i) (hi : i < 5426) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) (i-5369) := by
  simpa only [show 5369+(i-5369)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt12 (i-5369) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5426, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs373 : i < 373
  · by_cases hs261 : i < 261
    · by_cases hs188 : i < 188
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
    · by_cases hs292 : i < 292
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs345 : i < 345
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
  · by_cases hs393 : i < 393
    · by_cases hs384 : i < 384
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs385 : i < 385
        · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin7Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin9Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
    · by_cases hs405 : i < 405
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs413 : i < 413
        · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin11Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh13]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State13]
  by_cases h : i<5426
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5426 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5426) hj
    change Sat f (wantedMask (i-5426))
    rw [q]
    exact outGood f good _ hj
