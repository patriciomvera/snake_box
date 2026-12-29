import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6e480ca004, 0xe005, 0x6c281ce0c7043819404801900a0030010005, 0x82408802400a0030010005, 0x84408802400a0030010005, 0x86408802400a0030010005, 0x8340880350168064010005, 0x64012005, 0xb401a005, 0x13401a005, 0x1a806402a005, 0x2a806402a005, 0x9a02d00f203b01a8090032005, 0xd4d69002680b401d80a4032005, 0x5200ca06102480a4032005, 0xf004001e40e206502480c0032005, 0x5200f20710328124032005, 0x86441217007803300e206803281800a004d02200a4038005, 0x3280a404a005, 0x3280d404a005, 0x124019404a005, 0x150019404a005, 0x21103c819807603801800a404c005, 0x1b0ad4d05c01e00e806c032418c0a004702201000710328140052005, 0x25807103280ec05a005, 0x66302300980308154070005, 0x32812408a005, 0x32813408a005, 0x32815408a005, 0xd8507201d00d8044019408a005, 0x35900cc064019408a005, 0xd850330098005, 0xd4d052019009803c81a009a005, 0x34018c0b0053028012c08e046022010e006, 0x10e831814c096047022010e006, 0x114831814c096047022010e006, 0x118831814c096047022010e006, 0x8c02600b0038010006402c008, 0x9401a00700300148098048008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x5200d00570280124088008, 0x290110048014009, 0x198e0a401a00ae04d024811002400a, 0x7600b, 0x9601b007803001680a804800c, 0xa603300d805c028013408800c, 0x11a00d, 0x76013, 0x9a01d007803801a80c8048014, 0x4c80e4032015, 0x12a015, 0x12e017, 0xcf40260076018, 0x1ce0d806b82e014c0a004c823810e018, 0xd806302e014c0a004f826410e018, 0x492018, 0xdeb0300042019, 0x9402a00d006501a80c0052019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x28009902080ec052019, 0x4b014002080ec052019, 0x4d80f205701f00dc064019, 0x2800710308104076019, 0x2800790388104076019, 0x1c00a0030417c0b805a82b4076019, 0x9602800790388104078019, 0x5200d00650308134092019, 0x3c81840b2019, 0x920132019, 0x19ba04f027003c01c, 0xcdd663403c01c, 0x2b807c03001740a801c, 0x7601d, 0x7601f, 0x353414006001e4076020, 0x142021, 0x76023, 0x8240e806c0340194088024, 0x8340e806c0340194088024, 0x1b80bc052027, 0x69033ce1ae07702f816c0a604380dc052027, 0x34819e705b02b8052027, 0x69033ce0ff06082fc052027, 0x14e027, 0xd4d02a010e028, 0xe405c02a410e028, 0x6a01d00a90530290110028, 0x4b2028, 0x1c4062029, 0x960062029, 0x5041680a204c00ec070029, 0x37adb9203881a4076029, 0xb802a410007103601940a0029, 0x5c015207903881b00c2029, 0x3c81a40ca029, 0x7482a414a029, 0x960152029, 0x7602b, 0x1a14cf388c41a00cd050023811002c, 0x1ac0d502f01600ae056829011802c, 0x1a14cf386b01d80bc058029011802c, 0xd0a679c16202c, 0x4ba02c, 0x36819409a02d, 0xd0a679c35c0be055029811c02e, 0xd0a679c15c02e, 0x6202f, 0x3881bc09e02f, 0xd63685025c08f04381c4076030, 0x82031, 0xa800e2031, 0x76033, 0x2e807c03c01d40a8034, 0x1b407a02f01700b505682a4128034, 0xd20684c168034, 0x4ca034, 0xd20684c16c036, 0xd4d690016c036, 0x5e010007903a01a00b0038, 0x4b82480700300082039, 0x172039, 0x7a03b, 0x7e03b, 0x37ac0f0036819409a03b, 0x1bd6d4d01980c803b, 0x1bd607801c00cc03b, 0xd603b, 0x3440e203b, 0xe603b, 0x1800b905a82a40f003b, 0xc105c82a40f003b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0xcf4030414203b, 0x690337413406082e415203b, 0x1bd608083e418203b, 0x6f581d603b, 0xdeb03f81f803b, 0x331e03b, 0x33cc03b, 0x361603b, 0x6f5b72603b, 0xe004001820b505682a4140040, 0xd4d07002000fd05c02b4140040, 0x7002000c105f02e0140040, 0x6a68180040, 0x15005c00f207103601a009a041, 0x4081e40c2041, 0x4081e40e2041, 0x1bd607002040e2041, 0x1b40ca045, 0x18a045, 0xd8503601aa0c906303101600ad050021c098048, 0x6a68190048, 0x1c40a2049, 0x9904b024807883b01ce0d8064821c0e004c, 0x11683b01c80d006683201600ad050022010e04c, 0x1c40a204d, 0x6b1819c04e, 0x1c40a204f, 0x5c01e007103701b00d0050, 0x1c40c2051, 0x358c0e806c02c015a0a0044021c0e2051, 0xd630330190051, 0x6c281a8054, 0x6c281ac056, 0x22811087e02000f9074039c1c20d806802e0140060, 0x6e481c0060, 0x1bd607c02040e2061, 0x6b182900e7063821c0d0065, 0x1b40d2065, 0x6b1b4299e704681c40da065, 0x1d40da065, 0x1ca065, 0x1b6407503980d4066, 0x1b9205881c80e006a, 0x36c80f107503a415206a, 0x1da06d, 0x1de06f, 0x7c01e20ee07603a01a0070, 0x542070, 0xa801e2071, 0xdc96d941e4072, 0x1ea075, 0x1bd607c01f80f8078, 0x1bd607f03f00fc07c, 0x6bd40fc07c, 0x202081, 0x1a906802c015a0a004f0238110087, 0x1f20e807383601ae0b8053027c110087, 0x264112087, 0x2a4112087, 0x8c41ce0c605b826411c087, 0x8b41ce0d7054827c11c087, 0x25c11e087, 0x27c11e087, 0x11083b01780b0056829011e087, 0x29c11e087, 0x2bc11e087, 0x33c11e087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x5b827c12e087, 0x6b827c12e087, 0x43a0c6053027c132087, 0x1c1070833416a0b00568280132087, 0x7382a414e087, 0x11603d81dc0e80738318152087, 0x73832418e087, 0x8881d00e706c0340192087, 0xd483c81e20ea06c0354192087, 0x3900f10738360192087, 0x8801a00b00500238118088, 0x88c1a00b00500238118088, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x8c41a00b00500238118088, 0x114834019a0ad054828011c088, 0x11483c419a0b0056828011c088, 0xcc03601700a004c8258128088, 0xd403a01700b00548298148088, 0x11103a01c80d0066032418c088, 0x11803a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x11e089, 0x22207403601a00c9063028812408a, 0x353408b, 0x2b413a08d, 0x5682ac14a08d, 0x33415a08d, 0x14208f, 0x3534093, 0x5a8274132095, 0x2fc13e097, 0x492098, 0xd4d66e8142099, 0x5c82d4152099, 0x6082e4152099, 0x6082e416a099, 0x6082f415a09d, 0x6a681c20a1, 0x6f5b47e0a3, 0x5a82b41520a5, 0x23007c83d81d00e706c03181700a6, 0x4b20a8, 0x2c415a0a9, 0x3900f106c032418c0a9, 0x74839c1920a9, 0x7c83a41ce0a9, 0x6082f416a0ad, 0x4921c0080030416a0ad, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0x7f830417e0af, 0x7883bc1ce0af, 0x1820b1, 0x7c83d41aa0b5, 0x7c83dc1ce0b7, 0x7e02000f907a039c1b00b8, 0x26412e09201c00c0, 0x3a41ce0c7, 0x3c41a20c9, 0x3c41a20cd, 0x7f83dc1ce0d7, 0x7c83c41d20e7, 0x5420f0, 0x6f5b47e0f3, 0x41a119, 0x410129, 0x41a129, 0x422129, 0x428129, 0x41212d, 0x41812d, 0x42212d, 0x42812d, 0x43212d, 0x41012f, 0x41812f, 0x42212f, 0x43212f, 0x412135, 0x41a135, 0x420135, 0x432135, 0x41a137, 0x410141, 0x418141, 0x420141, 0x428141, 0x432141, 0x410149, 0x41a149, 0x422149, 0x42a149, 0x430149, 0x41214d, 0x42015d, 0x418171, 0x422171, 0x428171, 0x430171, 0x412175, 0x41a175, 0x41a179, 0x444199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4581a9, 0x4621a9, 0x4581ab, 0x4581ad, 0x4461af, 0x4421b5, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4381c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x4461f1, 0x4601f1, 0x4501f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0x1bd608083c418203b, 0x14006000ec052019, 0x28413203b, 0x1bd612c07001f20c105c02dc15a03b, 0xce03b, 0xdeb03e4076028, 0x8540ca0550120064018005, 0x6f5815803b, 0xdeb02e0076028, 0xdeb00ec05a018, 0x4d016807903280ec052024, 0xdeb01c0076018, 0xdeb02e4076018, 0xdeb03a0076018, 0xdeb0364076018, 0xd806802e016a0b0056829014009d04c821c058018]
def ts : List Step := [⟨0x6f58076018,68,0x6e02b0038802a024004b8092016902dc012801c016d0142006805000bf021a03fc080006402d805ac0300073010805a806b002b01f801700a9815200d401ac0b40161002800d801c8089009a00c4016804e011401440ac015a02b605580458000010205700ae8093016a02f404a0085022605640ab809202c6023c0418166⟩, ⟨0x37ac14807482a40e203b,24,0x20028005f80ff020002240450000010205700ae8093016a02f404a0085022605640ab809202c6023c041816f⟩, ⟨0x361421106803181600a6050026411c08703401940a00490120050010005,10,0x688021015800c0015000400340004062812e⟩, ⟨0x6f581b00b405802a414009904701c4076029,60,0x120015c04b00970184051800b80e9014005c4054817001ea05800200026016004a009a0117025c048c092003c0014003403b80ea01de056c07c8166000e05bc04200c501ac022c05a80bd010a044c0ac81570124023c0418012000002040ae015d0126058c030009400ba02f00aa8065⟩, ⟨0x1b0a0d4839c1b00d005c02c015a0a6050026411c0870328090032005,13,0x340004038c01800d4019e037c09d80c3027e04f000380c5⟩, ⟨0x37ac0d805802a414009904701c4076029,58,0x8801f01aa02b804a8160015e026c06101350256003c050801a025e04b009800a0017e05c007f810001c805cc07d00f402e402f00aa806500ba01800090089009a0228000008102b80574049816602de021006280d6011602d405e8094010a044c0ac81570124058c0478083⟩, ⟨0x1bd606c02c01520a004c82380e203b,28,0x244049c0060013008801dc04c00f401ea02fc02d016402e8022404501570124056c0458000012802d0040815c02ba024c0b1816f⟩, ⟨0x1bd605a02a00d003b,20,0x22e049001d800d00ee055c049015b00000250040816302de017807e005902b80574049808b⟩, ⟨0xdeb08441b00a804c82380e203b,45,0xfb02220448063810a0110055003d0058007e01f40358028004e00a400c00b0022e046c097015b016a02f4042811302b2055c049008f0106001c0b7805e01f80048000008102c6018002c815c02ba024c0458094⟩, ⟨0x6f582500d006082c01500a004c82380d003b,44,0x400c001180de028e0588068008800f40160019803f0050009c014815b000202d405e8085022605640ab8092011e020c0b3000702de031402f00fc002401640458000012802040ae015d0126058c07b0176⟩, ⟨0xdeb03601600a004c82380e203b,66,0x26004702ca00bc05000aa003c007c059003001b6038806f014b028e04080af811202a801ac00c012f0262046408c011502f00580099012902ee05d8030001200b203f00ba8049018a01340af00c1011402240ad015b01160000040815c02ba024c05a80bd01280214089815902ae02480b1808f010605980b78084⟩, ⟨0x37ac24806c02a00e203b,50,0xa8810b029204240470162011001e801f807d02c002ac0140029024e059408b01190238046800c000802ec01ac030015200b203f00ad808b016a02f4042811302b2055c049008f01060598003816f0028000004a008102b805740498163⟩, ⟨0x1bd611105201980a903881a00ae03b,30,0x5000e5005405c005800b4016a02f4042811302b2055c049008f0106001c0b78084018c022c00d80a4003e000004a008102b805740b18093⟩, ⟨0x6f583820c105802a414008e03880ec052024,56,0xec040405f000a006802340068052000a0494096013002f602b0064004a003602c80758030003e03780708144028c05200a38145009a01380ad015b02ac02d405e8085022605640ab8092011e020c0b3000702de0000040815c02ba024c0b18084018c022c0300094⟩, ⟨0x37ac14906602a40e206c01d80a404800c,30,0x31001100ea0028005813500a404dc002812f025804c0044804d000e05bc03000bc02aa019400d80a4003e000004a008102b805740b18093⟩, ⟨0x1bd611483601600a004701c4076029,53,0x2c0158028006980e7004605c0058017d0094006c05900eb0060007c06f00e102960134018802d009c02440ad015b02ac00040b3008400280000040815c02ba024c06300d602f403c80bc808b016a02f4042811302b2055c0490163011e020c0300094⟩, ⟨0xdeb05202500cc06082c015208e04681c40ae05002200ec052024,63,0x48c046813301c8029c07600b900da015402a0026007a01e407880d20048050007300a0028600a80bd815a02b602d0000800702de021006300d600ba02c004580b5017a0214089815902ae0248047808300c005c0040001f0000025005e015500ca02040ae015d0126058c02500eb02cc01380ab004d⟩, ⟨0x6f5829012806c03301820b004c023811a0710280110076029,44,0x188021c044002001cc009006980ac02fe0128075804d009c055805a000102cc021000a00c601ac02c004580b5017a0214089815902ae0248047808300c005c00bd00f2003e000004a008102b805740b18093⟩, ⟨0x1bd60a404a01b00cc06082c014008e0388110076029,44,0x15a023805700870110003801000a001cc03700700180003e000005a016f010805400bf00b00102057005a80bd010a044c0ac81570124058c047808300c00250054817002ba024c063017a01e405e40458166⟩, ⟨0xdeb05202500d806082c014008e0388110076029,40,0x15a023805700870110003800800a001b2037006e80ed030205c0000008102b8057404980b5017a0250042811302b2055c0490163011e020c0b3016f010803180bd00f202f2022c0a8017e⟩, ⟨0x1bd606803341820bf05e02c01480a0047022007602c,18,0x600104020c01a403401420282037c0768089011402480ad015b02b805740498166⟩, ⟨0xdeb05242800c105802a414008e03880ec052024,32,0x2fa0200004801f0306011408080fa011a003400c0125023a04c00ad815600000250040815c02ba024c0b1816602de0210063008b01780554032817c⟩, ⟨0x6f5829012806c03041600a004701c4076029,28,0x13e02ac050001c0034006c04f01820160022c000008102b8057404980b5017a0214089815902ae02480b1808f010605980300094⟩, ⟨0x37ac12806c03041600a004701c4076029,15,0x4ac0c20130030a00500000094010205700ae809302c605e80790179⟩, ⟨0x37ac0e806c034014008e044011407602c,15,0x19c0a6801f003a006c049015a02b6000004a008102b805740498163⟩, ⟨0x37ac2220a403601800b505802a40e203b,30,0x800860140039006c813e000002040ae015d012605bc04200c601ac022c05a80bd01280214089815902ae02480b1808f010603e80b30170⟩, ⟨0x1bd606c03001600a004701c4076029,54,0x3a80990014014c00f8165000602c8076803001ba06200c3801802e004d008d8138025a017c093812a025204a001f0160013002240ad015b01f205640ab809202cc001c0b7808400280000040815c02ba024c0b180c60116018004a015500ca05e80790179⟩, ⟨0xdeb03601600a004701c4076029,50,0x788022018604f0072004501f405c0058008d001a04a40978122022e046008a81860312051c0bf006002b605580008000010205700ae809302cc05bc04200c601ac05e80790179011602d405e8094010a044c0ac81570124058c0478083⟩, ⟨0x6f581b00b005002380e203b,33,0x98008c023409381230232046800c006b017e054802d016400b806280bd00f202f20224045007e02b605580458000012802d0040815c02ba024c0b1816f⟩, ⟨0xdeb02c40e203b,23,0x49c08c80410030016407e009800d403f4084009202b4056c0458000012802040ae015d0126058c0b3016f⟩, ⟨0x37ac0d805402800e203b,49,0x14602740408071815f01e003d808900f2001a05800aa017a00b203f00b3016f01d0032402500ca009c05580268123023e04a4090006b0030046408f007100de01b80668092011605680ad818b0318000004a008102b805740498163⟩, ⟨0x37ac0c1054823c0e203b,49,0xcb017004f405380e4017803e80aa800d00ca01800b380f7011a000004a008102c605980b7818c01d0033002500ca009c055802680a600e002940670123026c04840b8012d023e01c4037806e019a0248045815a02b605700ae8093⟩, ⟨0x1bd606c02800e203b,23,0x2200b2004402c002600c7018d02520480038806f00dc03340c5809202b4056c0ae015d0126022c0b7818c⟩, ⟨0xdeb03600e203b,42,0x5980320014018403c005c0218054803e006b003004d008d8123025204a00bd00140138010c05400f2013002b8079808c01f0063c03f007402b005680ad815600000250040815c02ba024c0b1816f⟩, ⟨0x37ac0d80548284076029,63,0x940240035010c0088072014a01b403f806c00ab0140006400700fa022804b402f8128007c058007c804b009c01340008166000e05bc0000081016c031806b008b016a02dc05e8085022605640ab8092011e020c041019002c6014007700f302ac02b807c0094013002300ac015a02b605700ae8093⟩, ⟨0x1bd606c02a414203b,49,0x7b016202cc017011b027204a409400080090013c04d006b00fa02fc0a9005a02c801700c8807201e4026005700f3011803e00280089011401f8033015802b4056c0ab008b016805bc00a80bb0320000004a008102b805740498163⟩, ⟨0x37ac0d806002a4076028,65,0xa3027e028802d80f201f403d003b8078021e001800f809d00d802e0017011b025204a0004004f00d602fc0aa005a02c80170044808a00fc01980ad80b402cc001c05b00150176000004080c601ac022c05a80b7017a0250042811302b2055c049008f010602080c80163032400e80b78072013005700ae8093⟩, ⟨0x3c41dc0ec07403341600ad0500238110070,5,0x14f0174038008780ed⟩, ⟨0x6c282900f107703b01d00d806302c015a0a2050026011c08803c81c00d0005,11,0x53805d00e9021c008000f819401d403bc0ae015d⟩, ⟨0xdeb03601800b605482600f203b,57,0x14c01fc035c0100110003e02400818105032a02b008380cd0084015803c807f00e8056c07c8166016c031805b8082032006480930016025200f80000072013002c0031808102b8022c05a80bd01280214089815902ae02480b1808f010604b40940160032605bc0ae8093⟩]
def os : List (Nat × Nat) := [(367,0x6f58076018), (368,0x37ac14807482a40e203b), (369,0x361421106803181600a6050026411c08703401940a00490120050010005), (370,0x6f581b00b405802a414009904701c4076029), (371,0x1b0a0d4839c1b00d005c02c015a0a6050026411c0870328090032005), (372,0x37ac0d805802a414009904701c4076029), (373,0x1bd606c02c01520a004c82380e203b), (374,0x1bd605a02a00d003b), (375,0xdeb08441b00a804c82380e203b), (376,0x6f582500d006082c01500a004c82380d003b), (377,0xdeb03601600a004c82380e203b), (378,0x37ac24806c02a00e203b), (379,0x1bd611105201980a903881a00ae03b), (380,0x6f583820c105802a414008e03880ec052024), (381,0x37ac14906602a40e206c01d80a404800c), (382,0x1bd611483601600a004701c4076029), (383,0xdeb05202500cc06082c015208e04681c40ae05002200ec052024), (384,0x6f5829012806c03301820b004c023811a0710280110076029), (385,0x1bd60a404a01b00cc06082c014008e0388110076029), (386,0xdeb05202500d806082c014008e0388110076029), (387,0x1bd606803341820bf05e02c01480a0047022007602c), (388,0xdeb05242800c105802a414008e03880ec052024), (389,0x6f5829012806c03041600a004701c4076029), (390,0x37ac12806c03041600a004701c4076029), (391,0x37ac0e806c034014008e044011407602c), (392,0x37ac2220a403601800b505802a40e203b), (393,0x1bd606c03001600a004701c4076029), (394,0xdeb03601600a004701c4076029), (395,0x6f581b00b005002380e203b), (396,0xdeb02c40e203b), (397,0x37ac0d805402800e203b), (398,0x37ac0c1054823c0e203b), (399,0x1bd606c02800e203b), (400,0xdeb03600e203b), (401,0x37ac0d80548284076029), (402,0x1bd606c02a414203b), (403,0x37ac0d806002a4076028), (404,0x3c41dc0ec07403341600ad0500238110070), (405,0x6c282900f107703b01d00d806302c015a0a2050026011c08803c81c00d0005), (406,0xdeb03601800b605482600f203b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x28d9464a2a51228814189a648423e114085a3f31e90e8c71232017a8b5c5642a613a091043c21d10c08543e61550a985482a2128093844822211008784342020f607803201880c305f82ec14c0a504d826012c08e042020c0e206f02b010c0560290138094048020 else (if page<2 then 0x5a52d255d0ad755d29f54f4a4251f28353e09d94e7a71d3729a34cb263d2ec919471238118e8c445e228512c88f437a1b10c48324049fc8fe07cb3d39e90f4477e3b59da8eba75838b9c58dde6bb332986cbbc5c02da16c8b5658f2b895a0ace5652b214cca46521 else 0x8be45d22c115c89d448614b09c83ec1e607b03881740b204d0257e13ea1ee6ed575fba61d16e7872cb8adc4edbb6b1b5759f6cf266eb2fd978c6162db129874c3660eb051818ba15cf2e75738b9b5cb2e3970cb815bf2de96f2b785ba2dcd6e4b715b6ada16c6b58)) else (if page<4 then 0xac6560eac9561a9f547ea014d2a40d132889441a1a509e80f3bb9cccde269133f99c4c766292f49764baa5d32d1963cb1657f2b595a4ace5652b1952ca92543297943c9fe4b3255928c94249d24d925c90e47f23e91ec8ee47523791b487e43b216907c6e634f1a6 else (if page<5 then 0xc4be257129893c43e2170d985fc2f616f0b5859c2c60d3019803c0160070017ffbf85fbefdd7edbf65f52fa17cebe6df32f877c1be05efef797bbbdd5ee6f717aebd6deb2f57799bbfddd6e8d70ab66dabad3f652b0fd826be95d5ae4d712b715b3ad956a2b4d594 else 0x6c9f64db24d8dec6b625b05d7feb735b5acad5e69eb4b39edcd565b72d996acb4659f2cd965cb2658b2a9952ca6e53328b943c99e4c31c38e0c6fe37319f8cec66e3331978b2c53e28f13b898))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6522 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6522 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6522 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6522 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 31, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6522 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 351) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg351 : ∀ k : Fin 1, 6565 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 6609 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (351+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 352) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg352 : ∀ k : Fin 1, 6609 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 6669 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (352+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 353) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg353 : ∀ k : Fin 1, 6722 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 6777 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (353+k.val)-6722) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 354) : 6722 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-6722) := by
  have h := origin5Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6722 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-6722) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6722+(i-6722)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-6722) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg354 : ∀ k : Fin 1, 6777 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 6826 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (354+k.val)-6777) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 355) : 6777 ≤ seedRef (i) ∧ seedRef (i) < 6826 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-6777) := by
  have h := origin6Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6777 ≤ i) (hi : i < 6826) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-6777) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6777+(i-6777)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-6777) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg355 : ∀ k : Fin 2, 6826 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 6867 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (355+k.val)-6826) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 357) : 6826 ≤ seedRef (i) ∧ seedRef (i) < 6867 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-6826) := by
  have h := origin7Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6826 ≤ i) (hi : i < 6867) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-6826) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6826+(i-6826)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-6826) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg357 : ∀ k : Fin 3, 6867 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 6912 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (357+k.val)-6867) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 360) : 6867 ≤ seedRef (i) ∧ seedRef (i) < 6912 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-6867) := by
  have h := origin8Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 6867 ≤ i) (hi : i < 6912) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-6867) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 6867+(i-6867)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-6867) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg360 : ∀ k : Fin 7, 6912 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 6952 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (360+k.val)-6912) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 367) : 6912 ≤ seedRef (i) ∧ seedRef (i) < 6952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-6912) := by
  have h := origin9Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6912 ≤ i) (hi : i < 6952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-6912) := by
  simpa only [show 6912+(i-6912)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-6912) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6952, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs354 : i < 354
  · by_cases hs352 : i < 352
    · by_cases hs351 : i < 351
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
    · by_cases hs353 : i < 353
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs357 : i < 357
    · by_cases hs355 : i < 355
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
    · by_cases hs360 : i < 360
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
theorem osLen : os.length = 40 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 40, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<40) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<40) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State10]
  by_cases h : i<6952
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6952 < 40 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6952) hj
    change Sat f (wantedMask (i-6952))
    rw [q]
    exact outGood f good _ hj
