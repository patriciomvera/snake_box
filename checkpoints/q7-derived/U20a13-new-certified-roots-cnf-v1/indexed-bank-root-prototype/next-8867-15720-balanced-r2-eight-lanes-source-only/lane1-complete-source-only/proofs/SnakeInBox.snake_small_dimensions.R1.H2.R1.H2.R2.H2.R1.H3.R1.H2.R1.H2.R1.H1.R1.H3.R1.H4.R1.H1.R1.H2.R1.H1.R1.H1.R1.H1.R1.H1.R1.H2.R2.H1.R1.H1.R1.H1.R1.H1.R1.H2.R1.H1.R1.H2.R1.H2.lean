import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0xcbb0248114004, 0x6520114004, 0xe005, 0xdeb819409202900a0030010005, 0x148044012005, 0xdeb81f40e80680328134048005, 0x1a80a404a005, 0x3280d404a005, 0x36a5b230b804a01e00eb05402000ce05001c00c0052005, 0xdebeb235362ac1550a404e02661270330092005, 0x10e831814c096047022010e006, 0x9401a00700300148098048008, 0x9402a00d00380148098048008, 0x112009, 0x4200d, 0x32f19490490240024010, 0xcbb0240114010, 0x8403e011, 0x184042011, 0x3880c4052011, 0x388144092011, 0xcbb6524124012, 0x32ec013, 0x6c93592013, 0x9a01d007803801a80c8048014, 0x42015, 0x9b02d80ce03e01c00dc064016, 0x12e017, 0xcdd65dc13c01e, 0x66e013c01e, 0x18404201f, 0x3f80fc06e01f, 0x17e07f02000fe079037015c07c01f, 0x3f817c09e01f, 0x3f817c0b601f, 0x7a021, 0x30817c0b2021, 0xba021, 0x142021, 0x9402a00d003801800a404c024, 0x3b80dc066027, 0x1dc0ce027, 0x14e027, 0x2f81740b805b82d41600a9053028013209604400d806a028, 0xd402e01600a90530290110028, 0xcf466e4150028, 0x6798150028, 0x4b2028, 0x3c80e406a029, 0x960152029, 0x2fc17007f03f41e008003f81f40f2071034019c07c030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x162031, 0x5a81d406a033, 0x166033, 0x4ca034, 0x3c80e406e035, 0x1bd7cbb08741240900450194092035, 0x3c81d40aa035, 0xbe03f010007d03881940b8035, 0xdd58aa81f808003881940c2035, 0x3c81d40ca035, 0x3e81e40ea035, 0x5a82cc14a035, 0x7a82d4166035, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0xcf383ac16c036, 0xd3703ac16c036, 0x4ce036, 0x3c81dc0ce037, 0x3f81e40ee037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x3c81dc0b2039, 0x9940ea039, 0x375629013809984b024e0be03f81f808003a01700a203c, 0xbe03f010007d03a01b00b803c, 0xbf03f810007f03b01b80bc03e, 0xbf03f810007f03d01d80bc03e, 0xbf03f810007f03d01d80dc03e, 0x17e03f, 0x2000c105e02d41600a004c8258110040, 0xe004001820b50548280122040, 0xe0030417c0bc05c02c0140040, 0xe004001820bc05c02c0140040, 0x2000ff07d03d81dc0c105b82d4140040, 0xe004001820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x34de0eb07083440e0048, 0xd4e69b4190048, 0xd6569bc190048, 0x3c81840b2049, 0x7301d60dc066832412204c, 0x6b203981c4075836c12204c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x3881b40ca04d, 0x3e81c40da04d, 0xd646a6c19c04e, 0x3f81c40de04f, 0x30817c0b2051, 0x69bf2900eb04881c40c2051, 0x1a2051, 0x1d60e003001680ac054, 0xd6481680ac054, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x1d40b2055, 0x17c0b2057, 0x3c81840b2057, 0x5e010007903b01d00d0058, 0xdb05e01700b7059029812c08003c81d00d0058, 0x1b2059, 0x3649af507003680c005a, 0x1ec0be05b, 0x3f81f40f605b, 0x758380126060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0x6b241c0060, 0x522060, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x3f81c40de067, 0x3f81e40ee067, 0x36a5b2307581e40e2069, 0x1d2069, 0xd9183c01d6070, 0x1e2071, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0xfe03f41f40f4076037017807c, 0x37561fc08003ac19a07c, 0x6eaf5921fc08003ac1ac07c, 0x3f810007e83d01d607c, 0x6eac1f807c, 0x55a07c, 0x8083f41ea07d, 0xab01fa07d, 0x6eac1fc07e, 0x1168248114086, 0x6520114086, 0x4c8244112087, 0x548264112087, 0x648264112087, 0x67824411e087, 0x6601b00b80500264128087, 0x66016a0a9050026412c087, 0x5b826412e087, 0x6b826412e087, 0x5b82a414e087, 0x6401a00cd0580280122088, 0xcc03041520a004c8258128088, 0x6601700a004c8258128088, 0x6601b00b80500264128088, 0x3300c105a826412c088, 0x648264122089, 0x5882a414a089, 0x1d608b, 0x8901b80bc050026812808c, 0x33412208d, 0x6082c4152091, 0x788304162091, 0x688334192091, 0x4420da05d0278136092, 0x12e093, 0x679c1d6093, 0x6601b00b8050026412c094, 0xda03d01780b805a82c8148094, 0x4420f407202f01700b505902b0150094, 0x2d4132095, 0x2701270304172099, 0x49e09e, 0x1a407202b01500a5, 0x4b20a8, 0x7883041620a9, 0x1d60ad, 0x7c02000f107703b01d00b0, 0xd903ac16c0b3, 0x4ca0b4, 0x30417a0b5, 0x7f830417e0b7, 0x1d60bb, 0xfe04001fa0fa07a03b01b80bc, 0x8083fc1820bf, 0x8083c41c20c1, 0x8083f41c20c1, 0x8083fc1fa0c1, 0x3dc1ae0c7, 0x1560aa8520270133096049c0cc, 0x7883841a20cd, 0x3841ba0cd, 0x3f41ba0cd, 0x3f41ba0d5, 0x3ec0fe07c03dc1cc0d6, 0x3f41ba0db, 0x3f41c20dd, 0x8002020fe07e03e01e00e0, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x37ae129, 0x37ae135, 0x37ae137, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x44a1a5, 0x4521a9, 0x43a1b3, 0x44a1b5, 0x43a1b7, 0x4401c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x4421cd, 0x4481e1, 0x4521f1, 0x43a1f7, 0x4381fd, 0x4421fd, 0x4481fd, 0x4601fd, 0x458201, 0x15509c04c824e, 0x55a259, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x13306d81ec0b805b82c814c096, 0x34d80eb, 0x1560aa84e026612c09381fa0dd, 0xd91e9b81fc0eb03c81c40dc06802f014009a01f, 0xfd07583741b00d006482c0122087, 0xeb0700278082021, 0x1b23cdc83ac1c20b505001e40d2040, 0x6c8c2020eb07083041000790340170070035, 0x6c8c1f00eb04f0260100021, 0x6c8c1d608003f81e40e807102680e006a005, 0x19b804f0240114021, 0xd9183e01d60e104f02000f8021, 0x24e0e004001820b50580280132040, 0x1b2307582a00fa07703a01c40d003801a80c0052005, 0x33cc1980bc02e016a0a004c825812208003c81d00d0035, 0xd9183e01d60e104f0244100021, 0x66e813c0920480104042012, 0x36460eb07083041780b8058026412808804001e40e806802000e006a021]
def ts : List Step := [⟨0x1b23cf38a4049c0eb07082c013208804382000fa07903881a0080021,33,0x6700ca013c06c00c100a8026c0178044008c00c001c811901bc041c082802600460094059003f007002c405d80ba01f4017006b80d200b402dc08200d5⟩, ⟨0x1b23cdc83ac13208904382000f207101a8084022005,27,0x2003f801300600050001802d00be025804b800d019c033c06a010401aa041806b00d901b8041c082800e0032034c07f0086⟩, ⟨0xd91e6e41d60a804001f40f207103400d4060005,9,0x4b022a00c001680d401ba041c082803f⟩, ⟨0x6c8c1d60a904001f40ee071034017007003501800a4022005,17,0x7f007800a4048800b01f600180020031019c033c08300d601b203780838105⟩, ⟨0x37ae1e008003841b008003e81c40d006503000d4060021,10,0x36007b0066032c040003c01b803780130025⟩, ⟨0x6c8f3ce0eb07082e016a09904402000fa07903881a00c004001c00d4060021,32,0xb001100490047010401fc08f00f201c602840440076021e012c02480ce019e0344069010601ac03740838105004c009402d00b70208035401f80b1⟩, ⟨0x375629013809984b024e06082fc16e08003e81e40e8071034019c060021,14,0x2700340064020404900bc00a6037006f00df020e008c0128086⟩, ⟨0x2aa14809c04cc25812705f01f808003e81d00e2021,6,0x338065009e03600118025⟩, ⟨0x6c8f37224e075838413208704001f40f20710200084022005,59,0x47803b007f00ea04800208059017c0304065812101e403b807500f601c6039407080e20134027404d802f008801180180039023e047001a811a0236033806780d0020c035806e80de020e0414059003f0070043801300bb017403e802e00d701a4016805b810401aa03f803f0012⟩, ⟨0x2000f106082d41520a004c825810e040,4,0xa8025805b00bb⟩, ⟨0x19b90bc04d025010007883ac1700b504c821c10007903a01a008003601a8084022005,29,0xea01c2010804c80370054022003b00180018012c0248006000800c001681230136011006a00260046006402d00b70208035407f00b1⟩, ⟨0x1b23cdce5d849c0eb070826412008003e81e4080021,57,0x7c018c017403200f20074001400380e301c201fc04c804700ec012c02480390248030004281220128004800a80000020029406700cf020c035806c80da01ba041c08280ad002e040c08080d30164016805b810401aa03f801f80380162043805d00fa00b8035c0690026⟩, ⟨0x6c8f53a10007883ac1c20b8050026412808704001f40f206803000dc06a005,25,0x7b018a031803200f2000a001c071807f0132011c03b004b009200e406700cf0208035408300d601ba041c082803f⟩, ⟨0x6c8f37224e07883ac1c209904382000fa0790300100042005,51,0x9c01a802a0228042007700ea01ca038404c8037011001d800c004b00920018018002d0246026c0220046024c030006a00d901b4037408381050046006408080d30164016805b810401aa03f801f80380162043805d00fa00b8035c0690026⟩, ⟨0x364624e08003ac1c20c105b826410e08003e81e40e20680300100070021,34,0x8f003500fe045004100f201dc024807180e500b0026404400760096012406700cf01a2041806b00dd020e041401300b2007e00e005880ba01f4017006b80d2⟩, ⟨0xd91e6e449c100075838413208704001f40f2071030010006c021,57,0x11e00ec01fc03a81200082016405f00f201dc03a807b003501c6039407080e20234032c04d009d012c0484016802f006004a004d8044008c033806780d001a8041806b00dd01bc041c08280b2007e00e00870026017602e807d005c01ae034802d00b70208035407f007e⟩, ⟨0x6c8f37224e08003ac1c209904382000fa0790388180080021,38,0x1a811e022803c807700e301ca01fc04c804700ec012c024803902520338067810601ac037408381050164016805b810401aa03f801f80380162043805d00fa00b8035c0690026⟩, ⟨0x6c8c1f00eb0708278100021,56,0xca00bc0230067006000e402780d8021e03040950085024e0250000807e001e0078008801c024a043801f80ba007003e802d005c0230005c081810101a602b407f0112022e044c05b80a501ae034808200d501fa03fc06a008901bc041c08280b3004c008c0128110⟩, ⟨0xdd5e6e452027012704041d60c104c824410e08003e81e40e206803080e406c021,47,0x1e4028806e00480130038007300ea01000298092005800ac061009d01500484016802f006002f406a00dd01bc037c08380260164040c08080d3007e00e002300ea01c2039c07200a20136011007f00ba01f4035c0690095⟩, ⟨0x67a33722650db06a01ec0c105c02dc12c091044021c06c028,8,0x800108016009d015000b401c00ba⟩, ⟨0x36479b913809382020f80758380182099048821c10007d03880d8042005,55,0x24006600b0017e02740218108006e0060003012d0110012c09600f901ce03a807280e401c20388051009b0088011805b80ce01a8036806e8107020a008c00c80cd01620218041810601ac02c805d80ba00fa040c08080d301fc025401f803801f4035c0690089⟩, ⟨0x1b23cdc89c049c10107c03ac1c00c104c824410e08003e81c4042005,28,0x18400f4049007f0090011c0258039025c00fc06700cf01ba041c082803801f4035c0690083020c0358044807d0206040406980fe⟩, ⟨0x36460fe07583041780b804c825010e08003c81c40c205002000dc06a021,29,0x5600a600d4028003401dc0204072807f013200f80120076009601280240039019c033c06e00dd01be041c0130083020c03580490105⟩, ⟨0x6c8c4cc24e0fe07001fc0eb06082e012208003e01e40ec0750388184080021,35,0x15802980a800a002d40408024021401fc025008a007c013404380ce019e034006e80df020e009801c0083020c035805d80ba01f4017006b80d2011e02380490105⟩, ⟨0x36479b9148099849c1fc0e006401fc0eb06082e012208804001f00f20760388184080021,30,0x55009e0150031002f802d005e01800180074009604c406a010401aa03740838105004c00e007d005c01ae0348041810601ac034c07f008f⟩, ⟨0x36479b908083e01d60c104f02000e2021,77,0x61018e017c03200600222012401f003000fe04b40410088026403b807380e001d403c407b00e501c8038407100a201360110023013001240308047012f012a01ac04a00150000004000e0012003c01f400b81030202034c05680fe014a0338067810401aa03fc06a00dd020e041406680380162020c08300d6011202c808800bb017403e802e010d0256035c06900b3⟩, ⟨0xd91eb2033210107e83ac1820bc050027812809204882000f207403880e006a005,17,0xa6018e029c055806300c4044404900c2017a0400084810501c603c007880e2⟩, ⟨0x37562aa13309384001c008083f01f00e006082e012208003a01c4080021,16,0x150015805a80bf0242033004700de020e00980668086017602e807d005c⟩, ⟨0x33cc2650db06a01ec0c105c02dc12c091044021c06c028,8,0x800108016009d015000b801c00ba⟩, ⟨0x1b23d6406642020fe07c03ac1c00c105e028013c094049024410007703880e006a005,15,0xf803f81340104033004900ce019e041806b01050112021807c80e5⟩, ⟨0x37562aa13309384001c008083f01f00e006082e012208003c81c4080021,6,0x1f8135011c00e007d005c⟩, ⟨0x1b23138099833210107e83e01d60e0060828013c094048821c100075038818003e005,57,0x6c0216043001100a800bc01dc03b00b50012018c03780810094042806380ca019001fc0478137011400f801d803f009a021c06700cf01a0035408101000212037408380cd0070020c08300d6011202ec05d00fa01ae0348059807a0202040c03e80f601c402480610105⟩, ⟨0x364610107c03ac18209e04001c406c021,72,0xa0008403480680130002802980c301920220015809d015004d80170030026804e404900c2027003e407700e701e803a807280e401c2028804d8045008c02f406781000212022406f8107020a009801c00b1016402ec05d00fa00b8043406b80d20166000800000950128005403d001601f8044008900a501a60404081807d003c0074099812b⟩, ⟨0x6c8c2020eb06082000f2077038817006e035,14,0x1e008e0184024803f8048008e0338067810601ac03780838105⟩, ⟨0x1b2308083e01d60c104f02000e2021,40,0x4401b402800200102007c04900c200fe023801f003f00e2012c025013b007204e800f001d0266033806780dd01be041c0828025007003e802e010d0256035c06900b30106041806b0089⟩, ⟨0x1bab07f03ac1c008003c81c40d006702a00f8070030,15,0x1b4035007800e4012801a005200a00208040809201b8037406f8107⟩, ⟨0xd9184001d60e0060827813208003c81d40e2021,56,0x88006807f001b0224027c05400a4016802bc05c80bc027a014c01a8059022803bc07480e601c603a007c00f701ea023403f808e006c00f801d803f009a021c05b80a5019c033c06d8107020a009801c00b10106041806b00b2017602e807d005c021a035c06900b3⟩, ⟨0x1d60e005b027806c021,8,0xfa0078081801d020203f80228044⟩, ⟨0xdebe6e02000eb070036018209e04c81dc0e806803280e006e021,40,0x4e00b801a8055022803b8072802801a6026400c01010128001c0818015000001f403d001e002c044800e80fc014a036406d00260046006401c00b1017403e806b80d2016402cc02e010d⟩, ⟨0x364610007f83ac1c00c104f026410007903a01a0070021,62,0x13802d006a015408a00ee0050039400c00a1000e028c000001000be00700300012003c01f4081810101a602b407f014000fe011c09f805800ec0220024804b014a033806780d10208035407f80d4020c035806c80da01ba041c08280260046006401c00b1017403e806b80d2016402cc02e010d⟩, ⟨0x1b2308003fc1d60e0060827813208003c81d00d0021,33,0xac012602b804c807601c601d007700ec0110016402c00bc027e00e40a080a501a203740838105004c00e005880b2017602e807d005c021a035c06900b3⟩, ⟨0x7041b00b8050026412808a,7,0x2b004980ae0132038c07700ec⟩, ⟨0x3ac1820b104f0184050021,10,0x540010005a007000e8012003c029407f80d4⟩, ⟨0x17808003ac1c00c104f026410007903b01d00d0021,27,0x2a0089002e01fc034c080810300fa051008a014300ec00c003a004b014a009801c00b1017403e806b80d2016402cc02e010d⟩, ⟨0x1b2308003ac1c00c105b827813208003c81c40c0021,50,0x31808b0222045401800f6005c03880540035022c015004a809b012800540000016022403f007f00d30202040c03e807a014a04000848026007002c805d80ba01f4017008680d701a402cc0490142028a04f8041810601ac03740838105⟩, ⟨0xd9184001d60e006082dc13c09904001e40e2021,62,0x32008b00cc03d808a8030006603880540144006a028002a0095013601ac04a0101002a000006980ad0020005807f001c003a004800f0146014a041006a80ff01a803700130038016202c805d80ba01f4017008680d701a402cc03f8082028a03740838092028404f80418105019c041806b00cf⟩, ⟨0xd9183e01d60c104f02000e2021,17,0x13f0090051c0a28092028404f809e00dd020e0414088012b0106041806b0089⟩, ⟨0xeb070030013c021,12,0x3c01f400e810301fc040402d005b016e041006a810d⟩, ⟨0x6eac2000f1075838013c09904001e40c2021,52,0x92021001f80390170023009f807601e603d804e009b028603b4075805400ae034006880dd020e009801c00b1016402ec05d00fa00b8043406b80d2016602a40a481030202034c04a8094002a02b407f001d002c004000e001e01fe035000900a5⟩, ⟨0xbc02000fe07903a01a006e035,3,0x12c0240039⟩]
def os : List (Nat × Nat) := [(282,0x1b23cf38a4049c0eb07082c013208804382000fa07903881a0080021), (283,0x1b23cdc83ac13208904382000f207101a8084022005), (284,0xd91e6e41d60a804001f40f207103400d4060005), (285,0x6c8c1d60a904001f40ee071034017007003501800a4022005), (286,0x37ae1e008003841b008003e81c40d006503000d4060021), (287,0x6c8f3ce0eb07082e016a09904402000fa07903881a00c004001c00d4060021), (288,0x375629013809984b024e06082fc16e08003e81e40e8071034019c060021), (289,0x2aa14809c04cc25812705f01f808003e81d00e2021), (290,0x6c8f37224e075838413208704001f40f20710200084022005), (291,0x2000f106082d41520a004c825810e040), (292,0x19b90bc04d025010007883ac1700b504c821c10007903a01a008003601a8084022005), (293,0x1b23cdce5d849c0eb070826412008003e81e4080021), (294,0x6c8f53a10007883ac1c20b8050026412808704001f40f206803000dc06a005), (295,0x6c8f37224e07883ac1c209904382000fa0790300100042005), (296,0x364624e08003ac1c20c105b826410e08003e81e40e20680300100070021), (297,0xd91e6e449c100075838413208704001f40f2071030010006c021), (298,0x6c8f37224e08003ac1c209904382000fa0790388180080021), (299,0x6c8c1f00eb0708278100021), (300,0xdd5e6e452027012704041d60c104c824410e08003e81e40e206803080e406c021), (301,0x67a33722650db06a01ec0c105c02dc12c091044021c06c028), (302,0x36479b913809382020f80758380182099048821c10007d03880d8042005), (303,0x1b23cdc89c049c10107c03ac1c00c104c824410e08003e81c4042005), (304,0x36460fe07583041780b804c825010e08003c81c40c205002000dc06a021), (305,0x6c8c4cc24e0fe07001fc0eb06082e012208003e01e40ec0750388184080021), (306,0x36479b9148099849c1fc0e006401fc0eb06082e012208804001f00f20760388184080021), (307,0x36479b908083e01d60c104f02000e2021), (308,0xd91eb2033210107e83ac1820bc050027812809204882000f207403880e006a005), (309,0x37562aa13309384001c008083f01f00e006082e012208003a01c4080021), (310,0x33cc2650db06a01ec0c105c02dc12c091044021c06c028), (311,0x1b23d6406642020fe07c03ac1c00c105e028013c094049024410007703880e006a005), (312,0x37562aa13309384001c008083f01f00e006082e012208003c81c4080021), (313,0x1b23138099833210107e83e01d60e0060828013c094048821c100075038818003e005), (314,0x364610107c03ac18209e04001c406c021), (315,0x6c8c2020eb06082000f2077038817006e035), (316,0x1b2308083e01d60c104f02000e2021), (317,0x1bab07f03ac1c008003c81c40d006702a00f8070030), (318,0xd9184001d60e0060827813208003c81d40e2021), (319,0x1d60e005b027806c021), (320,0xdebe6e02000eb070036018209e04c81dc0e806803280e006e021), (321,0x364610007f83ac1c00c104f026410007903a01a0070021), (322,0x1b2308003fc1d60e0060827813208003c81d00d0021), (323,0x7041b00b8050026412808a), (324,0x3ac1820b104f0184050021), (325,0x17808003ac1c00c104f026410007903b01d00d0021), (326,0x1b2308003ac1c00c105b827813208003c81c40c0021), (327,0xd9184001d60e006082dc13c09904001e40e2021), (328,0xd9183e01d60c104f02000e2021), (329,0xeb070030013c021), (330,0x6eac2000f1075838013c09904001e40c2021), (331,0xbc02000fe07903a01a006e035)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 282 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x3031810c0660230017f8bc65e12dd96c8b545842c195e0a224e026713349964b724c123c91c48421f10f48724362150f2c78a3b71d90e9873c39c1820b605802a714e0a6c520277136099c4c625f12607d433614e0a5839818a0a7051827813605101b80a8052028 else 0x4a1247523290d486240915a8ab44f227111088743d21e50ce866430a1550a284f421a0dd0608203ff9ff4fd47e73f31f7cfb87943c01dfcef470e3831c0ce006fe37d9be8dea6f03731b4cda46cf3561a94cfa676333198ccc464832318ccc5a62c314188cc2660d) else (if page<3 then 0x70237ddbd8dc46d7b6a5b3ed866b134b5a4ace9659b1e184ec1760ab05181ac035fa2f9d7cabdd5bb2d796a8b2958b2bf15e6af15782bb95a4ac055faae9572aa05492a4551aa745392935470a36512a88d442a1a50ba8493c89e04eda6f936a9734b725992c4953 else (if page<4 then 0x8a4c51e28d145895447223110d88544262110f6876c35216b09d84dc26a13309884bc212101078837c18a0b105782b41560a904b81ac0ba04100d7d03e65f0cf4a7a33cade50f257923c85e3ef1e7883c21de6ef27723b6dd80eba745ba29d0ce82728387dc30e16 else 0x29654b1a58526292d490a46521a8f7475a37d19288f4119fa4d7e5151d38b5c59e2c915e8ac455e2ad154))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4460 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4460 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4460 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4460 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 8, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4460 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 264) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4460 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (i)-0) := by
  by_cases hh128 : i<128
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := origin0Pg64 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hh192 : i<192
    · have h := origin0Pg128 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4460) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg264 : ∀ k : Fin 1, 4528 ≤ seedRef (264+k.val) ∧ seedRef (264+k.val) < 4603 ∧ seedMask (264+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (264+k.val)-4528) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 264 ≤ i) (hi : i < 265) : 4528 ≤ seedRef (i) ∧ seedRef (i) < 4603 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4528) := by
  have h := origin2Pg264 ⟨i-264,by omega⟩
  rw [show 264+(i-264)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4528 ≤ i) (hi : i < 4603) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4528) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4528+(i-4528)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4528) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg265 : ∀ k : Fin 1, 4736 ≤ seedRef (265+k.val) ∧ seedRef (265+k.val) < 4799 ∧ seedMask (265+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (265+k.val)-4736) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 265 ≤ i) (hi : i < 266) : 4736 ≤ seedRef (i) ∧ seedRef (i) < 4799 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4736) := by
  have h := origin5Pg265 ⟨i-265,by omega⟩
  rw [show 265+(i-265)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4736 ≤ i) (hi : i < 4799) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4736) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4736+(i-4736)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4736) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg266 : ∀ k : Fin 1, 4957 ≤ seedRef (266+k.val) ∧ seedRef (266+k.val) < 5088 ∧ seedMask (266+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (266+k.val)-4957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 266 ≤ i) (hi : i < 267) : 4957 ≤ seedRef (i) ∧ seedRef (i) < 5088 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-4957) := by
  have h := origin8Pg266 ⟨i-266,by omega⟩
  rw [show 266+(i-266)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4957 ≤ i) (hi : i < 5088) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh8) (i-4957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 4957+(i-4957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt8 (i-4957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg267 : ∀ k : Fin 2, 5088 ≤ seedRef (267+k.val) ∧ seedRef (267+k.val) < 5166 ∧ seedMask (267+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (267+k.val)-5088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 267 ≤ i) (hi : i < 269) : 5088 ≤ seedRef (i) ∧ seedRef (i) < 5166 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-5088) := by
  have h := origin9Pg267 ⟨i-267,by omega⟩
  rw [show 267+(i-267)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5088 ≤ i) (hi : i < 5166) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-5088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 5088+(i-5088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-5088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg269 : ∀ k : Fin 5, 5166 ≤ seedRef (269+k.val) ∧ seedRef (269+k.val) < 5245 ∧ seedMask (269+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (269+k.val)-5166) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 269 ≤ i) (hi : i < 274) : 5166 ≤ seedRef (i) ∧ seedRef (i) < 5245 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-5166) := by
  have h := origin10Pg269 ⟨i-269,by omega⟩
  rw [show 269+(i-269)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5166 ≤ i) (hi : i < 5245) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-5166) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 5166+(i-5166)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-5166) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg274 : ∀ k : Fin 8, 5245 ≤ seedRef (274+k.val) ∧ seedRef (274+k.val) < 5299 ∧ seedMask (274+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (274+k.val)-5245) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 274 ≤ i) (hi : i < 282) : 5245 ≤ seedRef (i) ∧ seedRef (i) < 5299 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (seedRef (i)-5245) := by
  have h := origin11Pg274 ⟨i-274,by omega⟩
  rw [show 274+(i-274)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5245 ≤ i) (hi : i < 5299) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) (i-5245) := by
  simpa only [show 5245+(i-5245)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt11 (i-5245) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5299, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs266 : i < 266
  · by_cases hs264 : i < 264
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs265 : i < 265
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs269 : i < 269
    · by_cases hs267 : i < 267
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
    · by_cases hs274 : i < 274
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh12]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State12]
  by_cases h : i<5299
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5299 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5299) hj
    change Sat f (wantedMask (i-5299))
    rw [q]
    exact outGood f good _ hj
