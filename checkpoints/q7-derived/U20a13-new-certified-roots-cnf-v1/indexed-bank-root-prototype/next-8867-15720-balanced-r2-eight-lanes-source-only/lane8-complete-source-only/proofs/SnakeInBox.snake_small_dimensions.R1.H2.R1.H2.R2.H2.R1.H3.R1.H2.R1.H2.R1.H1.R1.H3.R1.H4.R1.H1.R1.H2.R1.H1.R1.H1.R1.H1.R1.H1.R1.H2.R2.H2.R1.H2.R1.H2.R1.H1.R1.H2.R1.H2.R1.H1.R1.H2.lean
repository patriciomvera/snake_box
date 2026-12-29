import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x9002800c004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0x36460eb05400e006a0300148030010005, 0xd4e87382200eb068032410e0300100044010005, 0x127046005202000c8058010005, 0x4600b00380100064010005, 0xc8044012005, 0x148044012005, 0x148064012005, 0x114012005, 0x337011004c02401140500180044018005, 0x4401a005, 0x19b80508078020005, 0x6f5f6fa27007c03ac0b00300100064022005, 0x6402a005, 0x9382300580148080032005, 0x1a80a404a005, 0x9402a00d003801800a404c005, 0x6c8c1d60cc03e81c40c205c0280134060005, 0x37afac9cf3038015009804001840b0005, 0xf804401e007, 0x4400600200088038018008, 0x4400a00300100044018008, 0x6a7419c0300100044018008, 0x22006102680c0022008, 0x4600b002000c8058028008, 0x37ae26704f017804001f00d0064028008, 0x8c01840ae02000f8064028008, 0x8c01e40c20290100064028008, 0x46006e035010007c032008, 0x9402a00700300148098048008, 0x364612807582a00ea03801800a4048008, 0x2c806402e009, 0x112009, 0x1d600b, 0x4400a0030010004401c00c, 0x6f5c0b803c010006802800c, 0xdeb81840b603c010007c02800c, 0x6f5c0c205b01d808002800c, 0x19b8088026012008a043814006000c, 0xb402200d, 0x7a00d, 0xba00d, 0x353a22107583701a000d, 0x66e055427012c058023c0e004f02000c205e02c008003e00e, 0x17807c02200f, 0x4f807c02e00f, 0x4f80fc03e00f, 0x93c0be00f, 0x11e00f, 0xcbb0240114010, 0xca483ac120010, 0x184042011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x122011, 0x3592013, 0x4600b0038010006402c014, 0x9a01d007803801a80c8048014, 0x6f5c0e805c02c0154088014, 0x8f02780bc03e010007c034016, 0x2b80dc032017, 0x1f807c036017, 0x2f80fc03e017, 0x5b80fc06e017, 0x12e017, 0xcdc028403c018, 0xcf3066016a0a004b021c050018, 0x67983300b504f821c050018, 0xca483ac130018, 0x66e0130018, 0x5582aa0a0030010004101e00c0040019, 0x184042019, 0xa0030010004101e00d4060019, 0x1c80dc06a019, 0x3c8104072019, 0x3081640ae019, 0x3c81840b2019, 0x132019, 0x16c03e01b, 0x13601b, 0xcf037814009f04d025811c01e, 0xcf037817c0a004f825811c01e, 0x6781bc0be04f825811c01e, 0xcf037817c0a004f826811c01e, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0xd6485801c008002c014004001f, 0x18404201f, 0x2080fc05e01f, 0x2080fc07601f, 0x3f810407e01f, 0x4f817c07e01f, 0x30817c09e01f, 0x30817c0ae01f, 0x30817c0b601f, 0x3f81840be01f, 0x6f828413e01f, 0x93813e01f, 0x14006002000f204101e00d4060020, 0xa0030010004101e00e0060020, 0xa0030010004101f00f0060020, 0x5001720b10400104078020, 0x6b241c008002c01580a0020, 0xb0038010006102e01600a0020, 0xdd583f01c008003081600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0xdd584041f20f103081780b0020, 0xba021, 0x1b2307582000f206802c00e006a027, 0x14e027, 0xca483ac150028, 0x6798150028, 0x4b2028, 0x2aa12701e4072029, 0x2ac1550a404e024e0cc0280132096044021c098029, 0x1b2307581e40d2029, 0x1a1405702b005c02c, 0xaa807a02d, 0x1b2307581f40e2068030814009e030, 0x5c010007103601a00a0030, 0x162031, 0x166033, 0x4ca034, 0x2080e406e035, 0x5a80f4072035, 0xeb06002d8080036, 0xdb03d817c0b805b82c812c036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x5b80fc072037, 0x3c81dc072037, 0x5e010007903a01a00b0038, 0x2aa138099c082039, 0x9940ea039, 0x19e612702a0130039, 0x1a4106002e808003a, 0xd37690417403a, 0x15509c008203d, 0x17e03f, 0x34dc0c005d02b8158040, 0x19e70758300158040, 0x69bc190048, 0x30814409a049, 0x30814409e049, 0x1b2307581c40d2049, 0xd4e83ac1920a0048821c09c04c, 0x1d60de06b03501a00cf066832410e04c, 0xeb06e034019a0a0048823811004c, 0x1a9d07583701a00c9050024411c04c, 0x3980eb068033413604c, 0x3980eb068033414204c, 0x353a1cc075834018804c, 0x8841d60d4068033419004c, 0x6a7419804c, 0x1560aa8520270133096049c04c, 0x30814409e04d, 0x1840ba04d, 0x3e81c40da04d, 0x6a7419c04e, 0x30817c0a204f, 0x30817c0ae04f, 0x5801c008003081780b0050, 0x30817c0b2051, 0x30817c0ba051, 0x69bf2900eb04881c40c2051, 0x1a2051, 0xd6481680ac054, 0xd6481840ba056, 0x3f81840be057, 0x5e010007903b01d00d0058, 0x1b2059, 0x1f40c205d, 0x37561fc08003ac0c205d, 0x1550a404e026612c09380c205d, 0x1ba05d, 0x1be05f, 0x6b241c0060, 0x36a5b2307581e40e2069, 0xdbf6c8c1e0070, 0x1ea075, 0x6c8c1fa0f507582d40f8078, 0xd9183e01d6078, 0xfe03f41f40f4076037017807c, 0x7f02000fd07d03b01b807c, 0x6eac1f807c, 0x55a07c, 0x6eac3fc100075837817c07e, 0x6eac1fc07e, 0x6520114086, 0x4c8244112087, 0x648264112087, 0x75834019e0c90500244118087, 0x7381d60d0067832411c087, 0x4f824411e087, 0x67827c11e087, 0x7381d60d00678324122087, 0x1d60dd0678324122087, 0x66016a0a9050026412c087, 0x6601b00b5054826412c087, 0x4f826412e087, 0x5b827c12e087, 0x7381dc0d0067832812e087, 0x11283a01b00d006482e0132087, 0x7381d60cf066832413e087, 0x7381d60d0067832413e087, 0x67832418e087, 0x39c0eb06f034019e087, 0x6401a00a00488238118088, 0x6601700a004c8258128088, 0x3300d805c026412c088, 0x7201d00d8068032418c088, 0x5882a414e089, 0xcbb652412408a, 0x1d608b, 0x33412208d, 0x13608d, 0x8c41c00c00508278130090, 0x6c8c1f00eb0600278132090, 0x6c01800b105702b0150090, 0x6c01e00c005882b8158090, 0x11484001f20eb0680300162090, 0x73c2000eb0680300162090, 0x28413e091, 0x7882c4152091, 0x788344162091, 0x688334192091, 0x11083ac1bc0dc06b0350134092, 0x4500f206d03581a8092, 0x12e093, 0x166093, 0x1aa093, 0x3592093, 0x2d4132095, 0x13306d817c0b805b82c814c096, 0x28413e099, 0x27012703e4172099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0xfa077036c1a00cf066831813e09a, 0x17a09b, 0x1ba09b, 0x49e09e, 0x7f82fc16e09f, 0x6f836c19e09f, 0x1ba0a1, 0x4b20a8, 0x7c02000f107583401620a9, 0x1d60ad, 0x1d60af, 0x8083c41d20b1, 0x4ca0b4, 0x7c82e416e0b5, 0x7e83e41ea0b5, 0x4ce0b6, 0x1d60bb, 0x8002020fe07c03c01c00c0, 0x4e20c0, 0x3ac1c00c1, 0x6a83341920c5, 0x78834419e0c9, 0x7c02000f907883ac1a00c9, 0x7c83c41d20c9, 0x1d60cb, 0x3f41ba0cd, 0x8083e41ee0d9, 0x5220e0, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x33d20eb, 0x6df36460eb, 0x36fe0eb, 0x8083f41f20f1, 0x8083fc1f20f1, 0x8083fc1fa0f1, 0x36a60f2, 0x8083fc1fa0f9, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae161, 0x37ae171, 0x37ae179, 0x448191, 0x452191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43a19f, 0x46219f, 0x4401b1, 0x4481b1, 0x4521b1, 0x4621b1, 0x4401b7, 0x44a1c9, 0x4601c9, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x4601cf, 0x4401f1, 0x4421fd, 0x4501ff, 0x458201, 0x15509c04c824e, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3539a6f, 0x3591a9d, 0x3645ac9, 0x3755b23, 0x37adbab, 0x1b23ca483ac180040, 0x3ac1900c004c01840b2040, 0x6c8c1fa0eb06e036016a0a004c821c0f8078, 0x7583a01b00d00678324122087, 0x1ac903081680b2019, 0x13283c41d60e006c034019e0c90500264122087, 0x1d60d8068033c1920a004c8258122087, 0x1d60d8068033c1920a004f8264128087, 0xeb07002800c2059, 0x69bc2000eb06002c413e09004381840a2011, 0x197608801840920300100044014005, 0x10007c83c41d60d006482e0132087, 0x758380162081, 0x32ee0eb04f010407e02c, 0x75833c19a0a0049024410e04c, 0x160075838014008003081780b8020, 0x2640b003ac1c00a0040018407e020, 0xd4ee5d82c00eb07002801220800388184098020, 0xeb07002c4122041, 0x1b23075830016209002080fc072029, 0xd37e6e02200f907583781a00cf05c02801200610180080030005, 0xeb0700240082021, 0xcdc0aa84b01600a003801800a104c82000c205002080c004000f, 0xeb07002c4082005, 0x758330098004, 0xca483ac1c0060, 0xeb07003401920b104c8130082035, 0x1d60e0058826409a041, 0x69bc2c00eb070034019a0c804302000c204c02080fc072011]
def ts : List Step := [⟨0x3ac1c00d00588264082035,57,0xd7021e036407e808401de03840a10139026a04b804f00ec01d603a800101470290021408b016c017605a8040806701fc03fc0828001006a049c0350090011401d00b1806800d204980a7814e00fc0570047811f0228041c0b2811502c404200b4800301b605a00b58167⟩, ⟨0x2640b003ac1c0099040018407e020,8,0x1e003e00b00146023e04500838108⟩, ⟨0x69b81d60e00588284132041,43,0x1e80a5002a011c009402e805e02cc01140a4011601fc03fc0828035024201d80b1806800a202ac0b6808002dc05a4034812600fc023c08f8114020e0420093814f029c0454001816701b605940b1015c⟩, ⟨0x1d60e00588284132041,41,0x2500540058000015d00b000ec06d00ed0298052c0b780f00048052408b8035024202ac0b6808002dc05a4034812600fc023c08f8114020e0420093814f029c0454001816701b605940b1015c⟩, ⟨0xeb07002c4132041,38,0x128032016600b0053806c02b005c0055816d010005b808800350242049c045007602c601a00348126029e053803f015c011e047c08a010702ca04540b1010802d2000c0b380db⟩, ⟨0x758380162041,45,0x14401c40300055811e00dc0304030005f00ca016807c00b102c0051805d8120017e0200027004a009801200b88169012001a00348127024c053c0a701150006059c0b28162011e036c08f8114020e042003f015c⟩, ⟨0x32ec24f088028411403f0180080032005,8,0x2e002000680340062039002d00f8⟩, ⟨0x7583801a00b10508278130090,32,0xa024c0a0800802b4037801a002400fc000807681470184054006d8121029e05380a6804b0092052004900b60298052c0488172020a042007f80fe⟩, ⟨0x7583801620a104c014407e01f,69,0x7f01de04e401e810200e600b4015808300380104022002101760080002001f01500018009001e0014023000a807501ca02e0055017400cc04640ae0150024404900928010012003ec0400101028c05cc02580b6009204840a7814e029a0008076814c0296024408280ff028e0520049017201fc01f806d811f0228041c08400ab⟩, ⟨0x3ac1c00b105082600a203f,37,0x13c013804f804f8005012600dc004015a001c05d4055802400fc000807681470184054006d8121029e05380a6804b0092052004900b60298052c0488172020a042007f80fe⟩, ⟨0x19b8088028413008a02800c003c005,5,0xc001a03900070059⟩, ⟨0x1d60e0058828413003f,32,0xdc018c0568154009e016c0bb817600fc057000100ed01b6051c0908127029e05380a6804b0092052004900b60298052c0488172020a042007f80fe⟩, ⟨0x7583801620a9050017403e019,32,0x17003940b080340010007405680a2023205700910127029e05380a6804b016c004000100ed0298052c048810501fe036c0a38148012405c808400fe⟩, ⟨0x7583801620a905000fc03e019,36,0x7c022c00580ac0078006c03100630084057c0bc81220020000807680db028e0520049015802c0049c0a7814e029a012c05b014c029602440b90105021003fc07f015c⟩, ⟨0x3ac1c00be05a82c414005f02e00d403c019,46,0x410026007800b402200f700a6015802b8134028204f806a00c801480294055806c02b803080a80122024e053c0a7014d0096004000100ed01b6051c0ac00b60298052c048810501fe01640a4009202e4042007f00b5⟩, ⟨0x1d60e005882600be03f,44,0x1480578053009f005202a405680a2005805ec03f00c202a00484048008002020580093804b02f400540ac014f029c05340ae000201da036c0a380b60298052c048810501fe05e00248148012405c808400fe⟩, ⟨0xeb07002c413003f,43,0xf00218087010c0410059806f02f801d8008805a02f400540ac0178023e0450088010702b80488093814f029c053402580b60020012400100ed0298052c048810501fe036c0a38148012405c808400fe⟩, ⟨0x6b24554290138096049c06102e8160032014,13,0x3c0080013404300b3015a04880a7814e029a012c0400146⟩, ⟨0xcbb067832011806f034014009f04702280b00380100078032005,10,0x6e80d500a800d00220008004600f00038010⟩, ⟨0x1d60e0058828003c019,60,0x5a009807b805300a80338041804d010405fc09a012c028204f806a00c80148029405580b500d8057c0bf007602020200008814600b2016808f81140220041c0ae00c202a00488093814f029c05340258010000403b406d8147029002480ac00b60298052c0488172020a042007f80fe⟩, ⟨0xd37e5201d60b105482440c2051,7,0x2e007280aa023205340a6014b⟩, ⟨0xeb07002c4140098,48,0x236003c07080e30068060409c014101a80304052006400c202d40af80ab02f2016c0c0001502b0041c03f015c0230000807681470184054006d8127029e05380a6804b0092052004900b60298052c0488172020a042007f80fe⟩, ⟨0x1d60e005882600b001f,39,0xc000b801b001000340ba0034030202ac02d801500fc05700a801210244049c0a7814e029a012c05b001000920008076814c0296024408280ff01b6051c0a4009202e4042007f0182⟩, ⟨0xeb06001840b6040018007c032011,30,0xa5007a005e023403d80170050009c004000d023e0450090814f029c05340258010000403b40a6014b0122041407f80db028e052004900fe⟩, ⟨0xeb07002c413001f,73,0x11a021604800a100a0005a028400200a4003802000a98022028c0430046007501f800fc07c00b8030203900550034030802ac037005200c602ec056815400a0013c0a880b00306046408f81140220041c03f015c018405400918127029e05380a6804b016c0040024800201da05300a58091020a03fc06d8147029002480b9010801fc05f407d8182⟩, ⟨0x758380162098,39,0x4f004e013e013e001404980ab006e00200ad0177001c06140c1004b0092009003f00b6000403b40a38148012403080a800db0242053c0a7014d0298052c0488172020a042007f80fe⟩, ⟨0x353a0eb064828013e09904a021c0c20300100044018008,20,0x1f403a404c014001e403cc06881570156027c00c80180034044c0768121029e05380a6814c⟩, ⟨0x1a9d0e703ac19209f04381840a2011,4,0x148034801c00ab⟩, ⟨0x1d60e0058808003c011,61,0xc1023802b805900a700d601b0036818801c204dc09e8143026004b409700460012061c049815a001a00e8012007e02b8000807681470242049c0a7814e019a01640610150029a036c0ac004500a2052004900b60298052c0488172020a03fc07f00ee0202051802d011f0228041c0840186⟩, ⟨0x3ac1c00b105002440a0020,27,0x578052009f014c0288053806b00d8057007680c202a0036c093814f029c05340ac00b60298052c0488172020a042007f80fe⟩, ⟨0xd4e83ac14009f04b0244110087030817c0a201e,12,0x1ba015006a81340258050406a00a4014a02d406380ab⟩, ⟨0xeb07002c404001e,38,0x4f8099014402d0037818b0156062806380c3006806240ae0147024e053c0a700cd00b203080a8014d01b605600228051030c052004900b60298052c0488172020a042007f80fe⟩, ⟨0x1d60e0058814409801e,43,0x1e009781200254043806a809901b8027c08f81140220041c02d004500a203340618186018e016406100ab00ea060401a00360318051c0a400db02a0053405b014c0296024408280ff012405c808400fe⟩, ⟨0xeb07002c40a201e,45,0xfa01d003a407900f3028004f806e81560194031806280a40126028404a018d0156044c076804500a203340c300c7006800d80c600b6028e01640a40092018405400a6814c0296024408280ff01fc05c808400db⟩, ⟨0xd91e79849c19807582d414009f04c821c10007902c00d4060005,13,0x1300e401e403b80cb008e047c08a0124029e053802880cd⟩, ⟨0x3320de068028013e096048823811001e,7,0x37406a8054025604cc098012d⟩, ⟨0x6c8f3cc27012706601d60a004f82641100870400160060005,11,0x2ec078818f01ac033404000ee0202051808f8114⟩, ⟨0x36460eb06e036016a0a004c821c0f8078,3,0x54805f014e⟩, ⟨0xd4e83ac14009104382000fa07103401840a0030,12,0x2bc029004f807c014601f40768128029e05380a6814c⟩, ⟨0x34de0eb068828012208704001f40e206102e0140060005,9,0x14013e039c0498096032605340a6014b⟩, ⟨0x75838016201e,77,0x83011003e404480af020c02dc08180ba017202f005e80be032803dc07b00b800aa015007301450266050c0c80131025a04b80c880b5014e063806380c3006800d8038818c020205600668146008a016402d011102320474089811f0228041c03f015c016c0008076814702900248061015001b6049c094814f029c05340a6014b012205c8082810801fe03f80288186⟩, ⟨0x69bf2ed94807581c40c2051,4,0x6802a801c80db⟩, ⟨0xd37e6e01e20eb068033c1800a004f02641200870308160060020,23,0x2d4038016402b603c406f80f8020e0144049815a0068000807680db0242053c0a7014d0298052c0a38024⟩, ⟨0x34df9b807883ac1800b1050026412008703081600a2020,41,0xe901e603d408480d80136027409d013c028004fc09f0100031005640cb80d30188027c0520093006e00e00ad00340226044808a002400fc000807680db028e04840a7814e029a05300a580ab⟩, ⟨0x3ac1c00c9058828011c04f,35,0x2d0037809a014a02840558198017006580a3811900b60570093814f029c056002e0195030c03080a8014d01b602d80a6014b029002480488172020a03fc07f0108⟩, ⟨0x1d60e006482c414009f,48,0x16a03a00af80f201e6037409f00a202ac032806280c9012e02900cc80ed015603340638198017006580a3811900b60570093814f029c056002e0195030c02d80a40092018405400a6814c0296024408280ff01fc05c808400db⟩, ⟨0xd4e83ac14009104381840a2049,7,0x578052009f012a0250076814c⟩, ⟨0xeb07002c414004e,53,0xb501d0057c07900f301ba04f80510155019403140648097014803b4055814601f00668049819b033002e00cb0147023206180a4009200b605600ae005c032a049c0a7814e018405400a680db016c05300a5809102e4041407f80fe023e04500838108⟩, ⟨0x7583801620a0,43,0xcc0170199014a06700cd0093033603f00c081980170065802d81580232047c08a010702b8051c0a400920184054006d8123024e053c0a7014d030c01700ca80b60298052c0488172020a042007f80fe⟩, ⟨0x7c83c41d60cf06483001700b50588264120087,18,0x6600e0019e04c809b013f0276034006c010a021803f807f8112021a034c06200f4⟩]
def os : List (Nat × Nat) := [(365,0x3ac1c00d00588264082035), (366,0x2640b003ac1c0099040018407e020), (367,0x69b81d60e00588284132041), (368,0x1d60e00588284132041), (369,0xeb07002c4132041), (370,0x758380162041), (371,0x32ec24f088028411403f0180080032005), (372,0x7583801a00b10508278130090), (373,0x7583801620a104c014407e01f), (374,0x3ac1c00b105082600a203f), (375,0x19b8088028413008a02800c003c005), (376,0x1d60e0058828413003f), (377,0x7583801620a9050017403e019), (378,0x7583801620a905000fc03e019), (379,0x3ac1c00be05a82c414005f02e00d403c019), (380,0x1d60e005882600be03f), (381,0xeb07002c413003f), (382,0x6b24554290138096049c06102e8160032014), (383,0xcbb067832011806f034014009f04702280b00380100078032005), (384,0x1d60e0058828003c019), (385,0xd37e5201d60b105482440c2051), (386,0xeb07002c4140098), (387,0x1d60e005882600b001f), (388,0xeb06001840b6040018007c032011), (389,0xeb07002c413001f), (390,0x758380162098), (391,0x353a0eb064828013e09904a021c0c20300100044018008), (392,0x1a9d0e703ac19209f04381840a2011), (393,0x1d60e0058808003c011), (394,0x3ac1c00b105002440a0020), (395,0xd4e83ac14009f04b0244110087030817c0a201e), (396,0xeb07002c404001e), (397,0x1d60e0058814409801e), (398,0xeb07002c40a201e), (399,0xd91e79849c19807582d414009f04c821c10007902c00d4060005), (400,0x3320de068028013e096048823811001e), (401,0x6c8f3cc27012706601d60a004f82641100870400160060005), (402,0x36460eb06e036016a0a004c821c0f8078), (403,0xd4e83ac14009104382000fa07103401840a0030), (404,0x34de0eb068828012208704001f40e206102e0140060005), (405,0x75838016201e), (406,0x69bf2ed94807581c40c2051), (407,0xd37e6e01e20eb068033c1800a004f02641200870308160060020), (408,0x34df9b807883ac1800b1050026412008703081600a2020), (409,0x3ac1c00c9058828011c04f), (410,0x1d60e006482c414009f), (411,0xd4e83ac14009104381840a2049), (412,0xeb07002c414004e), (413,0x7583801620a0), (414,0x7c83c41d60cf06483001700b50588264120087)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 365 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1e78ed07483991cb8ddc6e036e1b58d486843401920c8c62230517e0ba05b82da1680b1455a29a14a0a3850828012a88bc40a1ff0fd07a83ca1e20ee87643921c70de865c2b613508684181be0d305802b013809304482100fc07d03401980c004d014009c04c003 else (if page<2 then 0x3b11d44e4c7183691ac4d1c68433b1950ca66502fb17b0b1a56f2b71588ab85572a914bca385172891414a064f527913b89d84e5270137099c4cc26192e496e4b525792b895a4ab24611ec8ca46122e914489844b22090e486843120c105481c4061ff8fc87d83e9 else 0x6523289932c8b62d315d8a2c2a5ed2ded65ab185862c2d60cae35622af1562a9354729e94d6a68530295549ea4c5122879416a0a503a7fd3fa9f54f9a7993b29d84daa67130297f4bda3a11ce8b3444a1650a284e426210505c8044009ff4fea7f23f09e88f2c794)) else (if page<4 then 0x83f419e05f0267ee3efdf70fad7d13e79f08f797bbbdd9ee6f5d7973c59df8ef4779bbc1dd6edd766bb31d88eba74fba79d38e9874aba51ca2e4f714b849bf6ddb6e63701b5ada96d13639b1ad856ba35b9ad4d676b2b579abad476a034f9a6cd2a692b3e599ecc5 else (if page<5 then 0x9ec4f5e7ad3d19e4cf1a7433939c8ce4271f37b9bb4dd66e93739b94dc66e13699b3cd9a6793299884b3e56b2a2947ca224f726693149864ab253929494648f244920c90247d23d91e48ee47520b8f6467a31b1808b745b627712589244821f30c8861c2d216509d else 0x1708b83dc1ae0b704b80dbe2dc96deb69db1ed716b0b495a16d05679b2dd8e6c6b605ae6d6eeb6d5a6ac8d5c2ac7530a4251f28ef473a38d1ae8cb463a30d0e286942da12d01e7b73d9))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5253 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5253 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5253 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5253 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5253 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 16, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 336) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg336 : ∀ k : Fin 1, 5405 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 5462 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (336+k.val)-5405) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 337) : 5405 ≤ seedRef (i) ∧ seedRef (i) < 5462 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5405) := by
  have h := origin4Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5405 ≤ i) (hi : i < 5462) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-5405) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5405+(i-5405)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-5405) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg337 : ∀ k : Fin 2, 5462 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 5516 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (337+k.val)-5462) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 339) : 5462 ≤ seedRef (i) ∧ seedRef (i) < 5516 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-5462) := by
  have h := origin5Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5462 ≤ i) (hi : i < 5516) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-5462) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5462+(i-5462)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-5462) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg339 : ∀ k : Fin 4, 5516 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 5565 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (339+k.val)-5516) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 343) : 5516 ≤ seedRef (i) ∧ seedRef (i) < 5565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5516) := by
  have h := origin6Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5516 ≤ i) (hi : i < 5565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-5516) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5516+(i-5516)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-5516) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg343 : ∀ k : Fin 1, 5565 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 5616 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (343+k.val)-5565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 344) : 5565 ≤ seedRef (i) ∧ seedRef (i) < 5616 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-5565) := by
  have h := origin7Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5565 ≤ i) (hi : i < 5616) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-5565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5565+(i-5565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-5565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg344 : ∀ k : Fin 1, 5616 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 5658 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (344+k.val)-5616) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 345) : 5616 ≤ seedRef (i) ∧ seedRef (i) < 5658 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5616) := by
  have h := origin8Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5616 ≤ i) (hi : i < 5658) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-5616) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5616+(i-5616)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-5616) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg345 : ∀ k : Fin 2, 5658 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 5710 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (345+k.val)-5658) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 347) : 5658 ≤ seedRef (i) ∧ seedRef (i) < 5710 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-5658) := by
  have h := origin9Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5658 ≤ i) (hi : i < 5710) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-5658) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5658+(i-5658)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-5658) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg347 : ∀ k : Fin 1, 5710 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 5753 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (347+k.val)-5710) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 348) : 5710 ≤ seedRef (i) ∧ seedRef (i) < 5753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-5710) := by
  have h := origin10Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5710 ≤ i) (hi : i < 5753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-5710) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 5710+(i-5710)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-5710) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg348 : ∀ k : Fin 4, 5753 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 5802 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (348+k.val)-5753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 352) : 5753 ≤ seedRef (i) ∧ seedRef (i) < 5802 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-5753) := by
  have h := origin11Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5753 ≤ i) (hi : i < 5802) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (i-5753) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  simpa only [show 5753+(i-5753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt11 (i-5753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg352 : ∀ k : Fin 4, 5802 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 5852 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (352+k.val)-5802) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 356) : 5802 ≤ seedRef (i) ∧ seedRef (i) < 5852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (seedRef (i)-5802) := by
  have h := origin12Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 5802 ≤ i) (hi : i < 5852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) (i-5802) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 5802+(i-5802)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt12 (i-5802) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg356 : ∀ k : Fin 9, 5852 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 5897 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (356+k.val)-5852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 365) : 5852 ≤ seedRef (i) ∧ seedRef (i) < 5897 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-5852) := by
  have h := origin13Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 5852 ≤ i) (hi : i < 5897) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (i-5852) := by
  simpa only [show 5852+(i-5852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt13 (i-5852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5897, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs344 : i < 344
  · by_cases hs337 : i < 337
    · by_cases hs336 : i < 336
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs339 : i < 339
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs343 : i < 343
        · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin6Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin7Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs348 : i < 348
    · by_cases hs345 : i < 345
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs347 : i < 347
        · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin9Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
    · by_cases hs352 : i < 352
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs356 : i < 356
        · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin12Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin13Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh14]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State14]
  by_cases h : i<5897
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5897 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5897) hj
    change Sat f (wantedMask (i-5897))
    rw [q]
    exact outGood f good _ hj
