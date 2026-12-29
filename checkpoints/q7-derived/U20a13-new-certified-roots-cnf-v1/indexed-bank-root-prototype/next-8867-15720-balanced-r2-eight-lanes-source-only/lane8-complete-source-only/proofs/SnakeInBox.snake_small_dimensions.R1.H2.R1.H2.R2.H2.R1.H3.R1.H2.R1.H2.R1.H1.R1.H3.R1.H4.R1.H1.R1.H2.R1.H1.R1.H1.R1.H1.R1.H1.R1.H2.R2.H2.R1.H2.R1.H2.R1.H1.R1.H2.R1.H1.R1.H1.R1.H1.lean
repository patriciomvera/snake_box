import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xcbb0248114004, 0xda8679841212807582a006a03000c8030010005, 0xd4e87382200eb068032410e0300100044010005, 0x4600b00380100064010005, 0xc8044012005, 0x248044012005, 0x148064012005, 0x248064012005, 0x2480a4012005, 0x337011004c02401140500180044018005, 0x4401a005, 0x13401a005, 0x19b80508078020005, 0x4400a00300148080022005, 0x6402a005, 0xd402a005, 0x4a024c0a801f80e006a030014806402e005, 0x9402a00d003501800a4032005, 0x4600b004902080d4032005, 0x19e608c02a013005f02c00a4040005, 0xcf309382300a804c0160040005, 0x1a80a404a005, 0x37ae04d02480d4052005, 0xa401a00b00500268124052005, 0x6b274de19807c83ac1700b5050026412208802c0140052005, 0x4400a00300100044018008, 0x4600b002000c8058028008, 0xcdc04601300380100058028008, 0x4600b00380100064028008, 0x9402a00700300148098048008, 0x9402a00d00300148098048008, 0x9402a00d003801800a4048008, 0x19760248044014009, 0x1d600b, 0x4400a0030010004401c00c, 0x19b8088026012008a043814006000c, 0x93c0be00f, 0x36440eb06802e01400990470220098010, 0xcbb0240114010, 0x184042011, 0x308144092011, 0x30814409a011, 0x30814409e011, 0x122011, 0x1c80dc032017, 0x1f80dc04e017, 0x67983300b504f821c050018, 0x8003e41e80e806c02e014009904a0244114018, 0x66e0130018, 0x184042019, 0x1c80d4052019, 0x1c80dc06a019, 0x132019, 0x66e013c01e, 0x49e01e, 0xa0030008203701a80c004001f, 0x16007001840b8058028013c04001f, 0x1ac90b003800f206102c814004001f, 0x6a742c00f107583801a20c9030816004001f, 0x1b23d37e79849c0eb060026412409004081e404001f, 0x18404201f, 0x2080fc05e01f, 0x2080fc07601f, 0x30817c09e01f, 0xcf304401500900438140060020, 0x1d60b1048810407c020, 0x1babd4e84001f40eb070037019408c03401840bc05a028013c092020, 0xb003800c205b02c014009e020, 0xb003800c205e02e01600a0020, 0x184082021, 0x4081840a2021, 0xeb070030013c021, 0x1c80dc052027, 0x6798150028, 0x348194092029, 0x34819c092029, 0x1b2307581a4092029, 0x1a1405702b005c02c, 0x162031, 0x3001740b405702b0080034, 0x4ca034, 0x7a82d412a035, 0xeb06002d8080036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x40810407e039, 0xd37690417403a, 0x4081fc08203f, 0x17e03f, 0x34dc0c005d02b8158040, 0x19e70758300158040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37520fe07e02040c2041, 0x4081f40e2041, 0x1e00eb07002040f2041, 0x1e00eb070024c102041, 0x1f00f00758380102041, 0x1ac907e0380102041, 0xd4e69b4190048, 0x69bc190048, 0x30814409a049, 0x1b2307581c40d2049, 0x6a742000eb06802440f804c, 0x6b203981c4075836c12204c, 0x3980eb068033414204c, 0x6a7419804c, 0x1560aa8520270133096049c04c, 0x30814409e04d, 0x1840ba04d, 0xd646a6c19c04e, 0x6a7419c04e, 0x4081840b2051, 0x4081c40c2051, 0x69bf2900eb04881c40c2051, 0x1a2051, 0x1b2059, 0x1b605b, 0x1f40c205d, 0xdd5eb202000eb06482440c205d, 0x37561fc08003ac0c205d, 0x4081fc0c205f, 0x1be05f, 0x6b241c0060, 0x4081f40e2061, 0x4081fc0e2061, 0xd6487f01d60bc05a82040e2061, 0x4081f40f2061, 0x4081fc0f2061, 0x4081fc0fa061, 0x36460f807803ac102061, 0x36a1b2107303900cc064, 0x36fdac907482a40f0070, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0x1e2071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x6b241f0078, 0x6eac4b0100075833c1920a0048822010e07c, 0x364610007c83ac1d00d805e02e016a07c, 0x7f02000fd07c83ac16a07c, 0x37561fc08003ac19a07c, 0x375610007d03c41dc0ec07403701a007c, 0x6eac3f810007d03b01aa07c, 0x6eaf5921fc08003ac1ac07c, 0x6eac3f810007d03b01b607c, 0x7f02000fd07d03b01b807c, 0x37561fc08003d01d607c, 0x6eac1f807c, 0x55a07c, 0xdd587f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0xff04001fe0fa07b03b817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x4c8244112087, 0x648244112087, 0x548264112087, 0x6c034013e09904a0244118087, 0x4f824411e087, 0xab055429013809603200d004c825c122087, 0x7381d60d00678324122087, 0x4f826412e087, 0x5b826412e087, 0x2000f907883ac1b00d006482e0132087, 0x7381d60d0067832413e087, 0x6b832418e087, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0x1ac90cc03e41b40b80500264128088, 0x7e039010007c83601aa0d006482e0152088, 0x19907403901b00d4066032418c088, 0x7201d00d8068032418c088, 0x648264122089, 0x5882a4122089, 0xcbb652412408a, 0x1d608b, 0xe603b01b80d0066832818808c, 0x33412208d, 0x12a08d, 0x1ba08d, 0x6c8c1f00eb0600278132090, 0x6c01e00c005882b8158090, 0x73c2000eb0680300162090, 0x7f42000eb0680300162090, 0x284132091, 0x1fd07803ac1b00c005a82c4132091, 0x28413e091, 0x6882c4142091, 0x7882c4152091, 0x788344162091, 0x688334192091, 0x68833c19a091, 0x1b205d02d8166092, 0x3592093, 0xda03d01780b805a82c8148094, 0x2d4132095, 0x35416a095, 0x1ba095, 0x28413e099, 0x5c82d4152099, 0x7c82e416a099, 0x27012703e4172099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x8b41f40de06e036c19409a, 0x36c13e09b, 0xff06f82000ff075837818009e, 0x7781c00df06d035819c09e, 0x49e09e, 0x7f82fc16e09f, 0x7f837c1ae09f, 0x7f837c1b609f, 0x1ba0a1, 0xda03d01aa0bc05c02d41640a4, 0x1a407202b01500a5, 0x7482c41520a5, 0x6c01e00c005882b81580a8, 0x4b20a8, 0x7883a41620a9, 0x7c82e416a0a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x4ca0b4, 0x7e83e41ea0b5, 0x3ec0f807b83981ac0b6, 0x4ce0b6, 0x7f83e41ee0b7, 0x7c83dc1d20b9, 0x1d60bb, 0x1560aa81fa0bd, 0x4e20c0, 0x3ac1c00c1, 0x1c407203501900c5, 0x78834419e0c9, 0x7c02000f907883ac1a00c9, 0x7c83641aa0c9, 0x7c83c41d20c9, 0x1d60cb, 0x1560aa8520270133096049c0cc, 0x3f41ba0cd, 0x7c02000f107703b01d00d0, 0x1b22d6383681ac0d4, 0xd6483681ac0d4, 0x7f83e41ee0d7, 0x3f41ba0db, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x6c8b2920eb, 0x69bb3ce0eb, 0x34d80eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x420119, 0x37ae119, 0x410127, 0x422129, 0x37ae129, 0x37ae141, 0x37ae149, 0x37ae161, 0x452191, 0x440199, 0x44a199, 0x450199, 0x44a1a5, 0x4521b1, 0x43a1b3, 0x44a1b5, 0x43a1bf, 0x44a1c5, 0x44a1c9, 0x4421cd, 0x4521cd, 0x43a1cf, 0x43a1df, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x43a1f7, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4581fd, 0x43a1ff, 0x4401ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x37adbab, 0x6f584e01fc08003e41d607c, 0x6eaf6440f807583801b00c9054028013209104081f80f8020, 0xdd5eb202000f107582440f804c, 0x33700de06c0340140099048822010e01e, 0x1babd9183e41d60d8068032416a0a004c821c102061, 0x375627008003e41d60d8050026410e07c, 0x1babd9183e41d60d80648300140099048821c102061, 0x6eaf64626507c83ac1b00c9060028013209004081840a0020, 0x3ac1900c004c01840b2040, 0x35380eb06402600c2059, 0x6a742000f107582440f804c, 0x3ac1c00a003081640a0020, 0x1ac903081680b2019, 0x6a744420eb068032012204c, 0xeb07002800c2059, 0x27013203ac1a00cd0500244110087, 0x337011004f024011406102780c0040005, 0x1bd7d9169b81d60e0058827812204c, 0x37afa6e15683ac1c008102080d406002d]
def ts : List Step := [⟨0x3647a6e075838016209e0488204098041,46,0x98009b026a023c04f006000c2018c04380c701ce01b40ab804d027401580298054007a00f801b80350272043007580ec01e6043c082004e00a003b409b00de0220042807a811702880504051805800ae010402380f6⟩, ⟨0x1b23075838016209e0488204098041,10,0xa7808700ba016c03e813e0278056008780a3⟩, ⟨0x34de100075838016209103e013004001f,28,0x8400fc034004300e201980a800ca018c032403a808701fc02f0034814f00d8042807e010f00fa04640a2009c0282050009f013c⟩, ⟨0xeb07002c413c09104081f00e2040,48,0x1d4053404980c400ec0110074807c01cc037008f8134024404c809780a201080200039807f011204640a200f4013805040a000ed026e027407a8110021401bc0ad00350272016802380a300fa04f809e005901e603d807600eb⟩, ⟨0x6b241e20eb070034019208103e016404001f,16,0x1f6025804800e2007201c80a9810702100428051807d023205100a08140⟩, ⟨0x75838016209e04882040f8040,50,0x1c006e00e20248061801402b8029803300160092039c06380c8010e056c037815a021e028c03e8000014802e409c00cc0174044c08c81440282050009f013c00b203cc0760050026e027407a81100214037802380350272016807b00eb⟩, ⟨0x3ac18009e04802040f80700280100060020,43,0x35c0330093000a021801d80bf01a400640200023021e028c05200b90222051007a009c028205000768137013a03d4088010a01bc00d40050026000004e009c805a0174033009f013c00b203cc07600eb⟩, ⟨0x353a100075830016209003e01840a2011,8,0x12a01b0061002900ea05040a0013e⟩, ⟨0x3ac1c00b104f02040f8040,34,0x8f813201800200044815e02be00980ae80470174013805181380272016803e80f4013805040a0013e0278016407980ec01d603b409b809d01ea03d8088010a⟩, ⟨0x34df9e608003ac1800b104f82400f8061,49,0xb501d0035805800c0012e026004a811f0260047408d8066005c0014053803400320034020002302be0028013802601d603b00828107009c000005200b9027004e406600ba022205100a08140027c04f00768137013a03d4088010a⟩, ⟨0x1fc075838016208103e0140080020,54,0x5400d600cc004c00b0049018e032005f008400a20110036009a0128026c03d0098012a041c00000a4017204e009c80cc0174044c08c8144013805040a0005001da04dc04e80f5022004280a980c502c20168051816000fa04f809e005901e603d807600eb⟩, ⟨0xf1075838016208103e0140080020,65,0xd601de02c806f80ac019c027c05080a201f20298009807b00f80198022001600de01240a780c7019004180840000014802e409c0139019802e80898119028805040a0005001da04dc04e80f5022004280a980c502c20168051816000fa04f809e005901e603d807600eb025a04d0097811c026204b00990162⟩, ⟨0x45a0ff07e83ac1b609f,6,0x6d010301b6038408500fc⟩, ⟨0x6d036410007c83ac1aa0c005b02c415207c02c0100040019,37,0xfa00cc024c00380e50006038c01980cb00a4000009c013900b402e80660113028803d002800ee013805040a0013e0278016407980ec01d603a40768137013a03d4088010a⟩, ⟨0xdd587f82000f907582dc13e07e,3,0x37c04f00a2⟩, ⟨0x3681b20cc04001f20eb06d03541800b605882a414008803e0160080020,19,0xc00598165019e04e402d013e0278016407980ec01d603a40768137013a03d4088010a⟩, ⟨0x75838016208103e0140080020,44,0x1420408070010102ce05980b200a2017001fc0730084010e058c08f8121023804d00900133026404c4097816202100428087809c028205000a980c502c20168051816000fa04f809e005901e603d807600eb⟩, ⟨0x34df94808003ac1620a004881f00c2051,19,0x24805300e700cc01c4063806700dc021c034807400ea043c0a08140027c04f005200ba⟩, ⟨0xdd5ec8c1f20eb068032416a0a004c821c102061,2,0x6b8149⟩, ⟨0xd6484001fe0eb06b035013e07c,7,0x5900998101013002700a08140⟩, ⟨0x33700ff06b834019209f04c824410e01e,5,0x14801ac038006280a5⟩, ⟨0x1ac9cdc04001fe0eb068032413e09904a02440f801e,17,0xb202380354098816b013005b00a08140018a029405600a4017204e006600ba⟩, ⟨0x34df9e607883ac16a0b104f826412208103e018406a01e,26,0x51008202da02440b50066002c01240a780c70190028c00000a4017204e009c80cc017405100a08140027c04f006280ce⟩, ⟨0x1d60e005882040f8040,47,0x470058813101a60200042008702dc02b005280ce006000c401e016802d203140b0816001da014007a0137013802740878110021403d4051807d0282050005200b9027004e402d00cc027c04f002c80f301ec03b007580ba⟩, ⟨0x1a6fcf309c01f20f107582c414009904081840b0021,33,0x1602a4019808d816a003003b4028004901a804d805280c7019000d801300460078009c088010a0000029005c81380272033005d01440282050009f013c⟩, ⟨0x69bc1f20eb06802d414009904b024410e0810308160052005,17,0x1700ce0548026011b00cc02c40b500d3019c04600a20141028004f809e00a5⟩, ⟨0xf907883ac1800b1050026412c09104081840b0040,31,0x52c06b8066002c01b00aa004f01da05c402480a5018e032007a8000014802e409c013900b4033005d01440282050009f013c00b203cc07600eb⟩, ⟨0x69bc2000eb06002c413e09004381840a2011,8,0x15e019803880c1005000a803a813c⟩, ⟨0x3757b2313283e41d60c9060028013209004081840a0020,2,0x6b814c⟩, ⟨0x3ac1c00b104f8264102040,49,0x174026c019801200050088008800c8173001400980b9017002a603440560110021403d402700a30000029005c81380272016806600ba022204640a2014100f0021c03f010f012002040b7807d028004f809e005901e603d807600eb⟩, ⟨0x1a9d07c83c41d60e006482d4140099043820404001f,9,0x16a007404640a201410280054c03e813e⟩, ⟨0x197608801840920300100044014005,4,0x320080014000a⟩, ⟨0x3ac1c00b10500264102040,55,0x12000f001f00a400200260015015a01240b900c7004c05dc033017602a600840270000014802e409c00cc0174044408b01440282021c03f010f012002040b7807d028004f809e005901e603b0023803502720168075805001da04d806f01750220042807a80f6⟩, ⟨0x1d60e00588264102040,44,0x15c03e006b806600e205dc0aa8026018605e006a004701bc05d401080f5009c028c00000a4017204e009c805a019802e808881440282021c03f010f012002040b7807d028004f809e005901e603d807600eb⟩, ⟨0x353b9b808003ac1920c00588260120020,20,0x182000803a800400120028013004e0000029005c8138019802e808881440282050009f0030⟩, ⟨0xd4e89c03980eb068024411008704081840a204f0148064028008,14,0x280154006401ac036001c00dc01c808981440282050009f0031⟩, ⟨0x67982c011807002a013006102e01600a0005,6,0x220013006200c009c8049⟩, ⟨0x1d60e006482c4102040,66,0x6e80dc016001dc06280b602a2054c03b017c02f601c40558124026804a00938122024a001809581290254012407c80a6018e03200bd00fb01ea028c05200b9022604640a200780144020c0a0808700fc043c048008102de0500018807d001c00c00bc8000027004e402d00ba019804f809e005901e603d807600eb⟩, ⟨0xeb07002c4102040,54,0x9a815202cc019c06f017c0028014806380c80058009800d001c02ee001c0a6806602fa0038018803002f202400438078010201f8041816f0232044c08881440282000003e80cc028004e009f01390278016802c80eb01d803cc05d0021021e03d802700a3⟩, ⟨0x6b241d60e00588244102061,65,0xfd0176037807b816b017a034007180cd01e4040806580f001f203fc07200a0013c04b009301230242047809a012001ce04c8098812f018e0320051009401e8023c043814101220190066014001d603cc0828107021003f008781040146017002d805e01da04dc04e805d01ea03d8088010a00b00104022817e⟩, ⟨0x35380eb06402a013006102080d4060005,26,0x42804a0096050c008808d022a05100890113002405380328105020c0424047013f027a04ec086803002720124086013c⟩, ⟨0x1a6e13803e41e20eb0680324150098040818408203f0180090028008,39,0x14c078802d0140007400d805f022c044c04a0145026804c0094812a01f203ac07600f3021002300470142021c0424051805e008a03b409b809d00ba0440085005800aa04e4024810c⟩, ⟨0xd6409c01e20eb06802c41300910408184082005,40,0x2280040000801b0016045808981470288050c045008b0302060000a80060092031c084808e0284043802700a300b801540208045001e014009b809d00ba044008500300272043009e013e⟩, ⟨0xeb070034016209804882040c2005,71,0x2d007d0065020000480b20153006a003001b80e90170040802980e60140027808f812e024804d00998132026204bc04a01170226028804e0144011a018c0440087030403ac07600f302120420087008e021e04f409d810d009c028c02d805e00a003b409b809d00ba03d407b0110021400ac02c0041008a05f80180139021804f009f017f⟩, ⟨0x75838016209804882040c2005,47,0x1f0022009f00f204d0032812f0024025008c811301380510046815300c6022006300c800ea060c0180109021c023808680a300b6017802800ed026e027402e80f501ec04400850058008201140bf0139021804f009f017f⟩, ⟨0x35900f0075838017c09904882040c2041,56,0x8801f0033806f013e01a80930123026804000328132026204bc06c00d901ae025008c814a01380510052008d0172018c044008700c402e8084810e011c043c09e813b021a028c02d805e008a03b409b809d00ba03d407b0110021404e009c810c027804f80a980c3⟩, ⟨0x6eaf59010007883ac12207c02480d4052005,3,0x580a38144⟩, ⟨0x37afb22d3703ac1c00d005c02c413209102480d4052005,10,0x54802502ac005801580c3014a029008580ba⟩, ⟨0xd6404001e20eb07002c413209103e01e0092005,38,0x5500b1023404700990131028a061c05280a401a6042c0450141030c02e8084808e028404380820050019c03b409b809d01ea03d8088010a018603200738049018e043009e013e⟩, ⟨0x1baa08003c41d60d006482d4132078,12,0x15c029006b80d3021602280a080ba021202380a1010e⟩, ⟨0x10007e83e41e20c905a826412208a,8,0x5e03b807d80d701a600d006700c3⟩, ⟨0x3ac1c00b104882040c2005,58,0x1a8164007001b809980700132024808000a401ac035408581460120062808c8079028e028804e0144031202dc032818801ce031c064018502a6030c0c200ba020e04f409d810d0146017002f00ed026e027402e80f501ec04400850058008201140bf0139021804f009f017f⟩]
def os : List (Nat × Nat) := [(344,0x3647a6e075838016209e0488204098041), (345,0x1b23075838016209e0488204098041), (346,0x34de100075838016209103e013004001f), (347,0xeb07002c413c09104081f00e2040), (348,0x6b241e20eb070034019208103e016404001f), (349,0x75838016209e04882040f8040), (350,0x3ac18009e04802040f80700280100060020), (351,0x353a100075830016209003e01840a2011), (352,0x3ac1c00b104f02040f8040), (353,0x34df9e608003ac1800b104f82400f8061), (354,0x1fc075838016208103e0140080020), (355,0xf1075838016208103e0140080020), (356,0x45a0ff07e83ac1b609f), (357,0x6d036410007c83ac1aa0c005b02c415207c02c0100040019), (358,0xdd587f82000f907582dc13e07e), (359,0x3681b20cc04001f20eb06d03541800b605882a414008803e0160080020), (360,0x75838016208103e0140080020), (361,0x34df94808003ac1620a004881f00c2051), (362,0xdd5ec8c1f20eb068032416a0a004c821c102061), (363,0xd6484001fe0eb06b035013e07c), (364,0x33700ff06b834019209f04c824410e01e), (365,0x1ac9cdc04001fe0eb068032413e09904a02440f801e), (366,0x34df9e607883ac16a0b104f826412208103e018406a01e), (367,0x1d60e005882040f8040), (368,0x1a6fcf309c01f20f107582c414009904081840b0021), (369,0x69bc1f20eb06802d414009904b024410e0810308160052005), (370,0xf907883ac1800b1050026412c09104081840b0040), (371,0x69bc2000eb06002c413e09004381840a2011), (372,0x3757b2313283e41d60c9060028013209004081840a0020), (373,0x3ac1c00b104f8264102040), (374,0x1a9d07c83c41d60e006482d4140099043820404001f), (375,0x197608801840920300100044014005), (376,0x3ac1c00b10500264102040), (377,0x1d60e00588264102040), (378,0x353b9b808003ac1920c00588260120020), (379,0xd4e89c03980eb068024411008704081840a204f0148064028008), (380,0x67982c011807002a013006102e01600a0005), (381,0x1d60e006482c4102040), (382,0xeb07002c4102040), (383,0x6b241d60e00588244102061), (384,0x35380eb06402a013006102080d4060005), (385,0x1a6e13803e41e20eb0680324150098040818408203f0180090028008), (386,0xd6409c01e20eb06802c41300910408184082005), (387,0xeb070034016209804882040c2005), (388,0x75838016209804882040c2005), (389,0x35900f0075838017c09904882040c2041), (390,0x6eaf59010007883ac12207c02480d4052005), (391,0x37afb22d3703ac1c00d005c02c413209102480d4052005), (392,0xd6404001e20eb07002c413209103e01e0092005), (393,0x1baa08003c41d60d006482d4132078), (394,0x10007e83e41e20c905a826412208a), (395,0x3ac1c00b104882040c2005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 344 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x276137099c4cc264131c98a4c125e12e496e465226111488243421810607ec3e81bb8db86d63671a90d0067a3231568a1050021a10208003fe1ee0f0077438e12308f045c20c0ff07c03a01cc0da06a834c16e0ac050027012608804282100fe07d0340180090027 else (if page<2 then 0x5c12e056f6b2d58eac2d612b0657dab8d51ca7a53a29a5498a4b50f282d414a074faa7c539299c4bfa5ed2f4914489a44121890247fa3f11f68fa47c23a11ce8b3451a1650767fd3fa9f84fa67943b39d44d6268233f99f8ca65e02ce9620b005552a51500a68524 else 0x74ab97dca0e4f72138a5c24de76f2b76dbb4dd36e1b705b80da36c73619ad6d6a6aeb531a80d31694b49da4acf9675333d99accb662b305948ca2650326592cc9564a324d924c8564031e98b6c5a62c3111876c3a61cb0e186ac2b615306d758b915c7ae35718b87)) else (if page<4 then 0x8dac67a32b18d8c045d22dd16d89c449624911087cc3aa1ab0c8862430e16507e833c11a0670308134075fdefe97ef3f71f8cfc47dc3eb5f50fa77cc3e45efef7d7bcbdddeecf737b53d8debaf26790bc59e02efc772bb49d9aecc7623af1d74eb57583a81d3ee9c else (if page<5 then 0xa3ad1ce8e5471a37d1ae8c7461a24d0e285742aa14509e84d425a12506a825409a04501e80d3e89eb4f4e7a33c69dd4eb27393949c8cdfa6e73729b8cd9e6212e2967ca8a53f2979444a164f7262923c91648524091f48f647923b91d48b244920b8f947823891c3 else 0xb0cd85ec23609b02d7d6b4d589abf559aac7560a97d4baa59511a73d38a977484a3fd1fa8f9477))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 5, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5253 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 325) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5253 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5253) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u13Bank14959) (i-0) := by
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
theorem origin2Pg325 : ∀ k : Fin 1, 5299 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 5342 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (325+k.val)-5299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 326) : 5299 ≤ seedRef (i) ∧ seedRef (i) < 5342 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5299) := by
  have h := origin2Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5299 ≤ i) (hi : i < 5342) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5299) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5299+(i-5299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg326 : ∀ k : Fin 3, 5342 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 5405 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (326+k.val)-5342) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 329) : 5342 ≤ seedRef (i) ∧ seedRef (i) < 5405 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-5342) := by
  have h := origin3Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5342 ≤ i) (hi : i < 5405) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh3) (i-5342) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5342+(i-5342)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt3 (i-5342) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg329 : ∀ k : Fin 3, 5405 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 5462 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (329+k.val)-5405) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 332) : 5405 ≤ seedRef (i) ∧ seedRef (i) < 5462 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5405) := by
  have h := origin4Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5405 ≤ i) (hi : i < 5462) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-5405) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5405+(i-5405)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-5405) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg332 : ∀ k : Fin 5, 5462 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 5516 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (332+k.val)-5462) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 337) : 5462 ≤ seedRef (i) ∧ seedRef (i) < 5516 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-5462) := by
  have h := origin5Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5462 ≤ i) (hi : i < 5516) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh5) (i-5462) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5462+(i-5462)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt5 (i-5462) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg337 : ∀ k : Fin 1, 5516 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 5565 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (337+k.val)-5516) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 338) : 5516 ≤ seedRef (i) ∧ seedRef (i) < 5565 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5516) := by
  have h := origin6Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5516 ≤ i) (hi : i < 5565) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-5516) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5516+(i-5516)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-5516) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg338 : ∀ k : Fin 6, 5616 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 5658 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (338+k.val)-5616) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 344) : 5616 ≤ seedRef (i) ∧ seedRef (i) < 5658 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5616) := by
  have h := origin8Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5616 ≤ i) (hi : i < 5658) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-5616) := by
  simpa only [show 5616+(i-5616)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-5616) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5658, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs329 : i < 329
  · by_cases hs325 : i < 325
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs326 : i < 326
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
  · by_cases hs337 : i < 337
    · by_cases hs332 : i < 332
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
    · by_cases hs338 : i < 338
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State9]
  by_cases h : i<5658
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5658 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5658) hj
    change Sat f (wantedMask (i-5658))
    rw [q]
    exact outGood f good _ hj
