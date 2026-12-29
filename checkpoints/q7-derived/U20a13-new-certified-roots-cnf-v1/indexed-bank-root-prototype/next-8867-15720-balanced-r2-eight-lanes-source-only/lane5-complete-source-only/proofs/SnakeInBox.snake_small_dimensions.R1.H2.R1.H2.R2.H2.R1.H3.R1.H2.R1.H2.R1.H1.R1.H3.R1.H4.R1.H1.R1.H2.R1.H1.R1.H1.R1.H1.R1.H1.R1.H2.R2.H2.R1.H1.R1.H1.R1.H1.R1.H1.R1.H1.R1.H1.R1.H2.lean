import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x7203501600a004f024808003e0140088028010005, 0xc8044012005, 0x248044012005, 0x54012005, 0x114012005, 0x337011004c02401140500180044018005, 0x4401a005, 0x26005, 0x6402a005, 0xd402a005, 0x3591a6d066032008a005, 0xa603300e206502e014009a005, 0x29c14602f01640a004f025012001c006, 0x21c04e017007801e006, 0x21d06302dc15209f047022010e006, 0x4400a00200088038018008, 0x1bd7d916b1c0c203c018008003e01900a0044018008, 0x4400a00300100044018008, 0x4600b002000c8058028008, 0x4600b00380100064028008, 0x8c01e40c20410100064028008, 0x5200b00500248118088008, 0x5200d0058028012408c008, 0x35380eb0640248120009, 0x43206a01d00b805800a, 0x14a02d013809600a, 0x1d600b, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0x19b8088026012008a043814006000c, 0xa603300b8050026812808800c, 0xa603300d805c028013408800c, 0x8f02780bc03e010007c03400e, 0x66e055427012c058023c0e004f02000c205e02c008003e00e, 0x5380dc05e028013c08c00e, 0x27807c02200f, 0xc405e00f, 0x2f813c09600f, 0x37817c09e00f, 0x11e00f, 0xcbb0248120010, 0x4600c204901c0064028011, 0x184042011, 0x3880c405a011, 0x3880c405e011, 0x388104062011, 0x308144092011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x1e40da06b035012407202d01580a8012, 0x41a07202d01580a8012, 0x42007202d01580a8012, 0xba015, 0x1c80dc032017, 0x66e0130018, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3645ac703081680b2019, 0x3c81840b2019, 0x47817e08f02f008003e01a, 0xcdc09c01bc0d8050026411c08804380ec03c01b, 0x16c03e01b, 0x13601b, 0x19b80cf037814009a04c823810e01e, 0xcf02f814009f04d025811c01e, 0xcf03fc14009f04d025811c01e, 0xcf037817c0a004f825811c01e, 0x6781bc0be04f825811c01e, 0xcf037817c0a004f826812c01e, 0x66e013c01e, 0x49e01e, 0x3f80fc06e01f, 0x3f810407e01f, 0x30817c09e01f, 0x30817c0b601f, 0xb0038010007f030813c09a020, 0xb0038010006102d814009e020, 0x6eac2c010107c8380182080030814009e020, 0x3538110075832013c092048014009e020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700a0020, 0xb003800fe07903081780aa020, 0xb0038010006102f01700b0020, 0x3a01b00d006482e01600a904b822010e028, 0xd406903300eb06c02e01600a9050026410e028, 0xab044a0eb06c02e01600a9050026410e028, 0x22507583a01820b0054826410e028, 0x22905c02d01600ac0548298110028, 0xd403a01700b00548298110028, 0x4b2028, 0xdeb83ac1c00c1054821c0c2029, 0x1a1405702b005c02c, 0x1b406202d, 0x3881b409a02d, 0x3881bc0ce02f, 0x19b8088027812008a04381c409e030, 0x5c010007103701a00a0030, 0x9c4072031, 0x60810407a031, 0x162031, 0x4ca034, 0x3c80e406e035, 0x1a6e0db03d81d60be05c029812c036, 0x4ce036, 0x5e010007903b01d00b0038, 0xd37690417403a, 0x7a03b, 0xba03d, 0x17e03f, 0x12704001d60de0678304160099047022010e040, 0xe0030417c0bc05c02c0140040, 0x4e2040, 0x80830417e041, 0x18a045, 0x1640ae047, 0x17c0ae047, 0x18e047, 0xd4e69b4190048, 0x3081640aa049, 0x3081640ae049, 0x3645ac703081680b2049, 0x192049, 0xa5016809804b, 0x17c0b604b, 0xfe83ac1b80d806683201700a9050026410e04c, 0xcc03ac1b00d0067833418c0b8050026410e04c, 0x6b201d60dc06c03541a00cf064826410e04c, 0xeb06f036c1a00cf066831810e04c, 0xe603b01b80cd065031011804c, 0xe603b01b80d0066832811804c, 0x3980eb068033413604c, 0x1fd07583781b80db06a033419004c, 0x6b204420eb06a034019004c, 0xd646a6c19804c, 0x1840ba04d, 0xd646a6c19c04e, 0x30817c0ae04f, 0x3f81840be04f, 0x3f81c40de04f, 0x19e04f, 0x5801c008003081780b0050, 0x30817c0b2051, 0x1a2051, 0x1b22d6381680ac054, 0x358e0fc03081740ac054, 0x1af6d63836c0ac054, 0x3c81840b2055, 0x1840ba055, 0x17c0b2057, 0x3c81840b2057, 0x3f81e40ee057, 0x3645ac703c81840b4059, 0x30817c0ba059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x35edac706c832413205b, 0x1af6d6383581a805b, 0x1f40c205d, 0x1550a404e026612c09380c205d, 0x1ba05d, 0x1be05f, 0x20d03901a80cc064, 0x1d2069, 0x1baa07c03c01d6069, 0x1d606b, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0x1d6073, 0x1ea075, 0xfe03f41f40f4076037017807c, 0xfe04001fa0fa076037017807c, 0x37561fc08003ac19a07c, 0x7f02000fd07d03b01b807c, 0x6eac1f807c, 0x55a07c, 0x2000ff07d03b81b80db065030413e07e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa077037817c07e, 0x6eac1fc07e, 0xcc03601700a004f8264110087, 0x12c07203500e806c03401920b805802a4110087, 0x548264112087, 0x6482a4112087, 0x3ac1b00d006783241700a004c825011c087, 0x25c11e087, 0x6601b00b8050026411e087, 0x67827c11e087, 0x29c11e087, 0x126087, 0x6601b00b80500264128087, 0xcc03e41b00a9050026412c087, 0x4f826412e087, 0x31c12e087, 0x7381dc0d0067832812e087, 0x3e20eb07403601700b00548280132087, 0x7fc1f20eb06f03681b00b80548280132087, 0x11283a01b00d006482e0132087, 0x31c14e087, 0x4b022507c83601a00c905c02c0152087, 0x7201f20d70680324152087, 0x67832418e087, 0x39c0eb06f034019e087, 0xcc03041520a004c8258128088, 0x12c06a01d00b805802a414c088, 0x7201d00d80648318188088, 0x7201d00d80680324188088, 0x1d608b, 0x9903980eb06e034019a08c, 0x12a08d, 0x13608d, 0x7381dc0d0067832818c08e, 0x39c0eb06f033c18c08e, 0x7381dc0de068033c19408e, 0x31c0ce057027812008f, 0x7401e00e00688338198090, 0x11083ac1bc0dc06b0350134092, 0x21d07703781a00cf06302e8158092, 0x4500f206d03581a8092, 0x4600f206d03581a8092, 0x2d4132095, 0x354132095, 0x136095, 0x17a095, 0x1ba095, 0x304142099, 0x6082e4152099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x36c13e09b, 0x49e09e, 0x30414209f, 0x6082fc16e09f, 0x7f830417e09f, 0x6f836c19e09f, 0x6082e41620a9, 0x7883041620a9, 0x7c83041720a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01d00b0, 0x80830417e0b1, 0x9c42020b1, 0x3e80f807a83901a80b4, 0x4ca0b4, 0x30417a0b5, 0x3ec0fe07b83981ac0b6, 0x4ce0b6, 0x7e02000f907b03a01b00b8, 0x1d60bb, 0x3f41820bd, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x6883341920c5, 0x6a83341920c5, 0x7483441920c7, 0x68833c19a0c9, 0x78834419a0c9, 0x7883a41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x1d60cb, 0x78834419e0cd, 0x3f41ba0cd, 0x7f837c1ae0cf, 0x7f837c1b60cf, 0x1b22d6383681ac0d4, 0x3dc1be0d7, 0x8083e41d20d9, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x6eab6fa0eb, 0x36fe0eb, 0x5560fa, 0x43210f, 0x37ae111, 0x37ae119, 0x37ae11f, 0x422147, 0x37ae149, 0x41814b, 0x42214b, 0x43014b, 0x37ae14d, 0x37ae14f, 0x37ae161, 0x37ae171, 0x37ae179, 0x43a18f, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43a19f, 0x44019f, 0x44819f, 0x4421a5, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x43a1b7, 0x4581c1, 0x44a1c9, 0x4521c9, 0x4421cd, 0x4481cd, 0x4521cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x4481d1, 0x43a1df, 0x4381f5, 0x43a1f7, 0x4581f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4501ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3645af7, 0x3755b23, 0x36f5b4f, 0xdebeb241d60e006082a410e061, 0x93c0be00f, 0x353811007583a01b00d006782e011008702400c0040011, 0x6f5f645a9c07c83ac1c00d006783341700a904382000c205c0260120060011, 0x6f5f6fa27007c03ac0b00300100064022005, 0x6f5c1d60e006082c415209004382000fa061, 0x1ac80ef072033c11007f03ac1d00e006c034419a0c905f028012008804381c406000f, 0xdebeb201d60e807003601980c9044021c100061028011002200f, 0x1bd707c83ac1c00d106082c415209004382000c2050]
def ts : List Step := [⟨0xdeb83e41d60e006082c415209004382000c2050,58,0x81010401e403f4023004501de038808600d5019e05500a40153027804ec09d01370176031c0250026011804fc0b400cc02dc05b407600f8023a04800af812301ea03a005e802001ac00100030019002600a800e802d025200200000068005603100ae015d024405800b10166⟩, ⟨0x37540f807581840b4059,10,0x4e00ad02c804800578165024805840af8123⟩, ⟨0x7f01fa0f4075833417807c,4,0x162045408f0121⟩, ⟨0x37afbaa07c03c01d60e004001c40c205a028013c06000f,7,0xa4048806502e002a40998134⟩, ⟨0xdebeeaf5900eb07003601a20cd06483041700b1048022010e08003e01c40a000f,37,0x650150023c0b600ba01fa0428059814802a204f40ab013a026e04e005d813401d00080004002b018805700000064011804380af812302520358034015d024405800b100b5⟩, ⟨0x6f5f5900f807803ac1c00d106683041700b1048022010e08003e01c40c2050,46,0x8500b7017400d404c008e011a015004880ea01d602780b98115016a05c80320051011804380998120023e048408980af02be048c004802001ac007400c8013005a00200000068005605700ae812202c004a40620162⟩, ⟨0x37afac807c03c01d60e006883041700b1048022010e08003e01c40c2050,50,0xf801a001e018c0328128014e02a0098012e02da018800d808000500278011002100aa0150006808b011405d00988133026802a8057801c02be048c000801d000c001400c8013005a00200000068005605700ae812202c004a40620162⟩, ⟨0x3645ac70b00380100079030814009e020,7,0x25004c008d00a8024404e0051⟩, ⟨0x1bd7d6403e01e00eb07003441820b8058824011008704001f00c2050,38,0x40009c0042015402a008b011404380460176015c02b00558175026204cc0900124015e04980b0815f0246001800c8013005a00200000068005605700ae812202c004a40620162⟩, ⟨0x3ac1b00d006783341920b8050026411c087,12,0x1ae0524080014d01c6036007380da017e034008f8113⟩, ⟨0x6f5f5900f807803ac1c00d806683041700b1048022010e08003e01c40c2050,44,0xa0021c05d0045021403f4059813d0292055809b8138016a02ec063817200c80098028808c02f004cc0af812301d0008006b0019002600a800e802d025200200000068005603100ae015d024405800b10177⟩, ⟨0x1d60de06b03501a00cf066832410e04c,7,0x3840a7808401a2034009000c4⟩, ⟨0x37afac807c03c01d60e006683041700b1048022010e08003e01c40c2050,50,0x8500b7017400d404a8172011c0234032008c02f4022c04c009f014a029802a009101d403ac04f01790266048008f8121022602bc0b0815f0246002401000d6003a0064009802d00100000034002b02b805740910160025203100b10177⟩, ⟨0x1bd7d6403e01e00eb07003341820b8058824011008704001f00c2050,45,0x840116029808c0054012203a8075809e02f003400460176015c02b0055817b0266048009200af024c05840af812301d0008006b0019002600a800e802d025200200000068005603100ae015d024405800b10177⟩, ⟨0x6f5c1d60e006082c415209004382000c2050,61,0xb101fe05480aa80e401c6039c07300e0016a02fc06801700118020001400a6013c008402a8054011602280be017702de00a800c8006017a03a000e8013004004a4098813301f4041406b011c023c047c090815f02460020000002d005603100ae015d024405800b1016600d003d807a816b⟩, ⟨0x37afb22d4e03e41d60e0068033c19a0b8054821c1000610260120060011,27,0x12807a0012000605e808c003a02220448076003800e005a00b480f8025205840af815d024405800040000005a02f803d0123⟩, ⟨0x3757b22d6404781d60dc06783241700a004c821c0f206102c8144098020,38,0x2600ba00d6008c0200116023201080700145009404dc06100c3018000a80510083010405e004e0092013c03e8082811f02c203100ae812202c00588049808a02be048c0b180d0⟩, ⟨0x37afbabcdc09601d60e006c034019e0cd06482e01620a004c821c10007c0308160098020,22,0x1200fe014c02cc0700156009404dc09c00c2005402080bc012b026603e8082811f024e048406200d0⟩, ⟨0x1bab148096049c1fc0bc03ac19a0bc05882000f807903b01840ba058,14,0x35006c00d201b4052015b016003f80b880b3024e048405b00b5⟩, ⟨0x6f5f757b22075838019e0c906082c415209904382000f80790308144098020,53,0xd801a40218064814b027205300ac015702aa060404d809400ac03c002b80ba01e8029808b817a0230028407500eb030005fc074011b025604cc09a811e023e044c0b0805e00be0574091016002c403d404980be02c6041808a80b5011405980af8123⟩, ⟨0x37ae0eb07003041620a9048021c100061,43,0x1d000b016a000600fc005003a030402b80bf01250118022805600ab00f400cc01900340062024c0be816b01ea03d8034012a02400490057812602be048c000002d005603100ae015d024405800b10166⟩, ⟨0x4520e806c03241880b805802a410e028,6,0x6680d400ba05200a180be⟩, ⟨0x337016007c83ac1c00c906203041600a904382000c205c028013c050020,26,0x7980b8017401480b2003e007402ec0ac813a030803c4025008e009c029804f005500a805840af812301ee02f807c0051⟩, ⟨0xf9075837019a0c906203041600a904c821c098028,13,0xc501b004e80428184029403b002d80e8023c044c07b80f8⟩, ⟨0xb003e41d60e006683241880c105802a410e08003e01840b205002780a0040019,13,0xb300a405600b20184007c02780b0815f024603dc07c0051⟩, ⟨0x37ae0f907583801a20cd064830415209004382000c2050,45,0x6c014800e40330014002a061c02580260022000c003803a030c022c0518038014a0614046010b021c046c094812a02660358093812102be048c02f005f00100000016802b018805700ae812202c005880b30183⟩, ⟨0x9601d00d805c02c01520a004c823c110087,5,0x1430274034c06080c3⟩, ⟨0x7381d60de067832411c087,2,0x6d80d0⟩, ⟨0x3e41d60e006f03601a20cc06483041600a904c824010e028,16,0x1f8041c06f018a031205400a700ca00b603a008f011f00bc03dc05f00f8⟩, ⟨0x1bd707c83ac1c00d1064830415209004382000c2050,40,0x28e053806a018a01a002300c2807602da00a800880030074062c053009e00aa0150045808a031003e005f01290266057c091805f00100000016802b018805700ae812202c005880b30183⟩, ⟨0xf907583a01bc0d806783041600a904c823810e028,13,0x13b0288031806980c8019a036c0a7005b00bc03dc07400bd⟩, ⟨0x37afa6e12703ac1bc0d8050026411c08804381c40b803c01880b8040011,21,0x1e0082007c005806e00d205780ad006000e800b801800fa01f60414093812102ba04880040000⟩, ⟨0x19b807c83c01d60c1054826410e070030817c0b2049,27,0x2e407981090174012806580a0009e0258092807d02c602b0055811f02420490093016102be048c07b80e8013c01f003d80a6⟩, ⟨0x37ae0f907803ac1c00c1054826410e08003081700b205002480c402200f,25,0x6e02bc01bc030018e005c063c0b380a600aa04cc07d00fb020a0574091016002c40598016802a004e03a005e809e⟩, ⟨0xf9075836019a0c806082a413208703081740ac054,14,0x5a01080102025404580a3014a0478090816102be048c07b80e8⟩, ⟨0x6f5c1f20eb07003341900c1054826412008704001840b2050,31,0x32807e00f9020e06400c8807b00f8027808f011f030603dc03d01230022004c00c802d0010000001580c402b80574091016002c4059809480e8⟩, ⟨0xd6405201f20eb06c03341900c105802a413208e04381840be05d02c0140050008,13,0xa8031a00600460078011a06440af807a02c4048c0530098⟩, ⟨0x2900eb07403781b80d606a033c19a0c105c02c0152099047021c0b00500260124050008,18,0x6c80df010a050403b00d3002e033403c80db0294053802d811e0226031002f00bd⟩, ⟨0x49c14807c83ac1b80d9068833c19a0c105802a413208e043817c0b405802a014009804901880a0022008,19,0x2ac04a003000f001c800c011a0150065008a012602c2057c09180f7017a029807700ed⟩, ⟨0x37ae0f907583801a20cd06082a413209004382000c2050,51,0x22005a0108006a0254046808c032a03b407701930116028c04c009f014a059c05300540122064809681330240047809080af02c2057c004805f030601e809180130054004400c818c005a002001580c402b80574091016002c405980000129⟩, ⟨0xdebeb201d60e00660320100061028004401e005,24,0x6e04bc03d807c00360200014005500a80084045800c011404c409980af0038057c0048008005a01e80b10123⟩, ⟨0xdeb83e41d60e0068830415209004382000c2050,39,0x1b0052003902ce019800a0054012200b001d800a007406580cb8013002201e800c818c023604a409501330246049c090805e00be0020000002d005603100ae015d024405800b10166⟩, ⟨0x1f20d006482e01600a9050026410e028,10,0x5e0148028604e8063005801d803e002f00bd⟩, ⟨0xdeb83e41d60e006082a413209004382000c2050,53,0xe501a40110063800200a6023006e014d027c04e004480ed0326022c01c00a600a802440c901970054004403d0019033202f40740129025a04cc08f8113015402bc00e015f0246017c0040000005a00ac062015c02ba04880b0016202cc060c07b8198⟩, ⟨0x35901ce0cf05801d60e0064830412c08e04382000c205f02c8140040019,19,0x2e807981640090012801f008e009c0144046018a014c05840af812302ba04880b00162⟩, ⟨0x6b202c00f907583801a00c906082c015208e04382000c205902800a0040019,24,0x168042004a80a3014a01540cd813f029c055c02c00ce007a00f004f011e024205840af812300bc03dc05f00f8⟩, ⟨0x37ae2aa12c038010006102c014006202000c805001e008,12,0xd8029001c806602ce005400a00540122046c0950133⟩, ⟨0x6f5c1f20eb070030415209004382000c2050,32,0xf4067001d819d00540044001800a000e00e80cd0198025204cc06b0123024e048402f005f00100000016802b018805700ae812202c005880b30183⟩, ⟨0x337016007c03ac1c00c105c026411c08804382000c205f02c814009e020,15,0x4f4023813701e602ec06380ba009405c0047004e00a203a004f00a6⟩, ⟨0x39e0eb06c02e01600a9050026410e028,6,0x2c8142027205000a7014d⟩, ⟨0x6b2039c16007c03ac1c00c906082e013208e044021c10006102f81640a0020,10,0x46018a033e057c091815d024405800b100a6⟩, ⟨0xdebeb201f00f0075834419e0c9047821c0c205f02e01640a0011,42,0x5700ac012e00bc01b001a026004b800f806100360200025002200420228061010e012004c409000aa024802bc00e015f024600240ae812202c0058804c801d000c0014008802a005a00200948000⟩, ⟨0x6f5c1d60e006883241820a904c824010e08003081700b2050,60,0x3c019c0218073009203cc05d0170011c013802880dd01180688080814600b804f409b0005022004ec09d0137003a00440c480c10186030001501a1014c0154094813301f403ec0af812300bc0020000002d005603100ae015d024405800b10166033c02f40d0009e01d203a00c1805f⟩, ⟨0x33702aa148096043a19e08083181820a904d026410e06102e813c02200f,15,0x1d005200750206011400800c70094012c013002a0002000007400bd⟩, ⟨0x1c006082f01700b005001fc07e01f,3,0x1cc0268071⟩, ⟨0x84429c05e02d01640a004f026012001c006,4,0x1c01fc096012f⟩, ⟨0x37ae0eb07003441920c1054826412008704001840b2050,70,0x4780ac004a02b803b809a006e06980d2010d030804e809b80c50174036006c810a010a0230059014a027e055c085810f021c041802d008a016a02d80b8009d0116028c04c009f014a068c08d8132024004780898124015e049c090815f02460004004800000bc017c01580c402b80574091016002c405980c1819e01d003a403f009e⟩, ⟨0x37ae0eb07003241820a904c824010e08003081700b2050,56,0x3c019c0218073009203cc08080ba009405c00a3005c027a0014047004e00a204ec09d0137003a004404600c10186030001500d10342029802a8129026603e80af812300100000016802b018805700ae812202c005880b3019e017a068004f00e901d0060c02f81a7⟩, ⟨0xd640a404b021d0cf04041d60d8068032418c0c10548268132087030817402200f,16,0x11805e00d2002a024e04840ae812202c0058807400e90114022c0af8123⟩, ⟨0x33701c008f03041780b8058028013c07f02f008003400e,3,0x694011804a⟩, ⟨0x3ac1b00d006783341920b8050027c132087,2,0x610178⟩]
def os : List (Nat × Nat) := [(367,0xdeb83e41d60e006082c415209004382000c2050), (368,0x37540f807581840b4059), (369,0x7f01fa0f4075833417807c), (370,0x37afbaa07c03c01d60e004001c40c205a028013c06000f), (371,0xdebeeaf5900eb07003601a20cd06483041700b1048022010e08003e01c40a000f), (372,0x6f5f5900f807803ac1c00d106683041700b1048022010e08003e01c40c2050), (373,0x37afac807c03c01d60e006883041700b1048022010e08003e01c40c2050), (374,0x3645ac70b00380100079030814009e020), (375,0x1bd7d6403e01e00eb07003441820b8058824011008704001f00c2050), (376,0x3ac1b00d006783341920b8050026411c087), (377,0x6f5f5900f807803ac1c00d806683041700b1048022010e08003e01c40c2050), (378,0x1d60de06b03501a00cf066832410e04c), (379,0x37afac807c03c01d60e006683041700b1048022010e08003e01c40c2050), (380,0x1bd7d6403e01e00eb07003341820b8058824011008704001f00c2050), (381,0x6f5c1d60e006082c415209004382000c2050), (382,0x37afb22d4e03e41d60e0068033c19a0b8054821c1000610260120060011), (383,0x3757b22d6404781d60dc06783241700a004c821c0f206102c8144098020), (384,0x37afbabcdc09601d60e006c034019e0cd06482e01620a004c821c10007c0308160098020), (385,0x1bab148096049c1fc0bc03ac19a0bc05882000f807903b01840ba058), (386,0x6f5f757b22075838019e0c906082c415209904382000f80790308144098020), (387,0x37ae0eb07003041620a9048021c100061), (388,0x4520e806c03241880b805802a410e028), (389,0x337016007c83ac1c00c906203041600a904382000c205c028013c050020), (390,0xf9075837019a0c906203041600a904c821c098028), (391,0xb003e41d60e006683241880c105802a410e08003e01840b205002780a0040019), (392,0x37ae0f907583801a20cd064830415209004382000c2050), (393,0x9601d00d805c02c01520a004c823c110087), (394,0x7381d60de067832411c087), (395,0x3e41d60e006f03601a20cc06483041600a904c824010e028), (396,0x1bd707c83ac1c00d1064830415209004382000c2050), (397,0xf907583a01bc0d806783041600a904c823810e028), (398,0x37afa6e12703ac1bc0d8050026411c08804381c40b803c01880b8040011), (399,0x19b807c83c01d60c1054826410e070030817c0b2049), (400,0x37ae0f907803ac1c00c1054826410e08003081700b205002480c402200f), (401,0xf9075836019a0c806082a413208703081740ac054), (402,0x6f5c1f20eb07003341900c1054826412008704001840b2050), (403,0xd6405201f20eb06c03341900c105802a413208e04381840be05d02c0140050008), (404,0x2900eb07403781b80d606a033c19a0c105c02c0152099047021c0b00500260124050008), (405,0x49c14807c83ac1b80d9068833c19a0c105802a413208e043817c0b405802a014009804901880a0022008), (406,0x37ae0f907583801a20cd06082a413209004382000c2050), (407,0xdebeb201d60e00660320100061028004401e005), (408,0xdeb83e41d60e0068830415209004382000c2050), (409,0x1f20d006482e01600a9050026410e028), (410,0xdeb83e41d60e006082a413209004382000c2050), (411,0x35901ce0cf05801d60e0064830412c08e04382000c205f02c8140040019), (412,0x6b202c00f907583801a00c906082c015208e04382000c205902800a0040019), (413,0x37ae2aa12c038010006102c014006202000c805001e008), (414,0x6f5c1f20eb070030415209004382000c2050), (415,0x337016007c03ac1c00c105c026411c08804382000c205f02c814009e020), (416,0x39e0eb06c02e01600a9050026410e028), (417,0x6b2039c16007c03ac1c00c906082e013208e044021c10006102f81640a0020), (418,0xdebeb201f00f0075834419e0c9047821c0c205f02e01640a0011), (419,0x6f5c1d60e006883241820a904c824010e08003081700b2050), (420,0x33702aa148096043a19e08083181820a904d026410e06102e813c02200f), (421,0x1c006082f01700b005001fc07e01f), (422,0x84429c05e02d01640a004f026012001c006), (423,0x37ae0eb07003441920c1054826412008704001840b2050), (424,0x37ae0eb07003241820a904c824010e08003081700b2050), (425,0xd640a404b021d0cf04041d60d8068032418c0c10548268132087030817402200f), (426,0x33701c008f03041780b8058028013c07f02f008003400e), (427,0x3ac1b00d006783341920b8050027c132087)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x21610a88504262110ff87603931a60d2c69033619a0cc465a3281928c8c63630e1868bc85e22ed1728b345902b815a8a2450828013509984b6257125091845c1ec0f187303941ba0d606903441680a8052c27a133061830416e08f04481f80f007403900b0056028 else (if page<2 then 0x4b0a5712949484a324d924891f48f24311d08b445022450fe8554122088ff47c33db1d6ceb071b3831bf8dde6e735e1a54d16672322982cc005f92f4179cbcc5d829694a8a5051e28b1454a2650c25e12d89524a324192048fa47823b91d88e846822b1114882431 else 0x668b319986cb965931b58ccc6362ab10187cc3561730a584ebeb5ef2f4d7a4bc55e22e656fab7c5a22b35574aae554aa75538a935482a1d4e0a6c533a9754b8a4c52428fd470a36518a83940aa0350127f93f49f14e4a6cd3609ae4d2265d32498a4c4261930a96b)) else (if page<4 then 0x815407601d0077fdbf91f92fc37ddbeadf52f3d79cbcd5e5cf2b78b3bf5df6ef777abbd1dc6ede752ba85d30e9774ab9b1cd4e6372eb8a9be6df26f8b7b1ba4dd16e236a9ab4d596aa3509a5cd276913479a3ad0f6853425a08d0267d33d99e8cf066db3699b0cd7 else (if page<5 then 0x9794bc65e12ef9774bb65d92eb9754b6256d2a394549c64d5262930497e4b9253904c80a3eb1ee8ee47063811bf8de46ea36f1b68dac6d234d19e8c2c58e2ad13d894449a23311288443c61df0ed873c3961a70b785b42b21570aa853c2120ed058822c10a06902e else 0x50ea873436a1a50ca86142fa16d0b27f93f99facfba7db3ec9f54f9a7bb3db9e1ceca74f3a19d04e7e73d3969c64e1a6c53589a9cd4a6a33509a6cd326973419a04cc2635306982cc126072f7))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5123 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5123 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5123 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5123 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5123 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 38, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5123 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 358) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5123 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5123) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.u13Bank12566) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg358 : ∀ k : Fin 9, 5123 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 5179 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (358+k.val)-5123) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 367) : 5123 ≤ seedRef (i) ∧ seedRef (i) < 5179 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-5123) := by
  have h := origin1Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5123 ≤ i) (hi : i < 5179) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-5123) := by
  simpa only [show 5123+(i-5123)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-5123) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5179, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs358 : i < 358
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<61) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<61) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2]
  by_cases h : i<5179
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5179 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5179) hj
    change Sat f (wantedMask (i-5179))
    rw [q]
    exact outGood f good _ hj
