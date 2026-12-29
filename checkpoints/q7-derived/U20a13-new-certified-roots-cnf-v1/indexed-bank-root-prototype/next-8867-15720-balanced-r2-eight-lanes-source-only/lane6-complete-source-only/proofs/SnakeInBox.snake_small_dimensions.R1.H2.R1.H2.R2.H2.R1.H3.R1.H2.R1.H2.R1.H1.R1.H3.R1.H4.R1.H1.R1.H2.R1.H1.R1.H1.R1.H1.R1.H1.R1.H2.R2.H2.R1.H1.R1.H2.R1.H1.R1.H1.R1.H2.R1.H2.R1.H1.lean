import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x9002800c004, 0xd3702e815c0ac0490228024004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0xd9183ac15008003c81a00b003801800a4010005, 0x148044012005, 0x2480a4012005, 0x4401a005, 0x6402a005, 0xd402a005, 0x15402a005, 0x4600be0580148080032005, 0x19e608c02a013005f02c00a4040005, 0xcf309382300a804c0160040005, 0x1a80a404a005, 0x1b23cf303ac15009803880d4060005, 0x67982300a804c0160082005, 0x2a813408a005, 0x37ae07d03c8154092005, 0xdeb821808c02600b0038010007, 0x11802f816005202000c803c010007, 0x148044012007, 0x1b806402e007, 0xcf3046015009e04c0160040007, 0x1b80a404e007, 0x3380a404e007, 0x4400600200088038018008, 0x6f5c4e005801800a404001900a0044018008, 0x8c01e40b00290100064028008, 0x9402a00d003801800a4048008, 0x9402a00d003801800a404c008, 0x930148064014009, 0x1d60c8054024010e009, 0x1d600b, 0x2a00d, 0x4200d, 0x93c0be00f, 0xcbb0240114010, 0xca483ac120010, 0x184042011, 0x2080c4052011, 0x308144092011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x32ec013, 0x6f5c0e805c02c0154088014, 0xdeb81f40f205c02c0154088014, 0x42015, 0x19b806c034017c0a0048821c03c018, 0x8003e41e80e806c02e014009904a0244114018, 0xca483ac130018, 0x66e0130018, 0x184042019, 0x132019, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x18404201f, 0x30817c0ae01f, 0x6b241fc0fc07002000b001f, 0x30817c0b601f, 0x3f81840be01f, 0x19b808c027813006102a80dc052020, 0x16007001f40f206102f01700b0020, 0xb0038010006102f01700b0020, 0x7a021, 0x184082021, 0x1b2307c03ac13c021, 0x1d40ca025, 0xca483ac150028, 0xcf466e4150028, 0x6798150028, 0x3c80e406a029, 0xbc02000fe0790338160070029, 0x3c8104072029, 0x1a6e0cc03ac12c09104401e4072029, 0x2aa12701e4072029, 0x2ac1550a404e024e0cc0280132096044021c098029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0xf807803ac0d2029, 0x162031, 0xda02f01700b50590290128034, 0x34dc0ba05a02b8158034, 0x4ca034, 0x3c80e406e035, 0x6f5c0e805c02c0154088035, 0x3e81e40ea035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0x4ce036, 0x3f81e40ee037, 0x364617807c03ac10007f03681a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00b0038, 0x172039, 0x375629013809984b024e0be03f81f808003a01700a203c, 0xbe03f010007d03d01b00b803c, 0x15509380fa03d, 0x2aa12704001820b004c8258110040, 0xe004001820bc05c02c0140040, 0x15507002000c105c02c0140040, 0xe004001820be05e02c0140040, 0x4e2040, 0x4081e40c2041, 0x4081f40c2041, 0x18a045, 0x18e047, 0xd4e69b4190048, 0x30814409a049, 0x30814409e049, 0x3881840a2049, 0xe783ac1a00cd048823811004c, 0xe603b01b80d0066832811804c, 0x7e83ac1a00bc050024c12204c, 0x6a743980eb06e034012204c, 0x3980eb068033414204c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0x353a1cc075834018804c, 0x8841d60d4068033419004c, 0x6a744420eb06a034019004c, 0x6a744420eb06c834019004c, 0xd646a6c19804c, 0x30814409e04d, 0x3881840a204d, 0xd646a6c19c04e, 0x30817c0a204f, 0x3881840a204f, 0xcbb87381d609103f81840be051, 0x4081c40c2051, 0x1d60c804801c40c2051, 0x69bf2900eb04881c40c2051, 0x1d60ce06401c40c2051, 0x1a2051, 0x1ac903f81840be054, 0x1aa055, 0x1f40c205d, 0xdd5eb202000eb06482440c205d, 0xdd584001e20eb07403400c205d, 0x37561fc08003ac0c205d, 0x6b2043a0eb066832414009a04b02380c205f, 0x6eaf37021d08003ac17c0a004d02580c205f, 0x3f81ec0ee05f, 0x1be05f, 0x4081f40f2061, 0x4081fc0f2061, 0x4081fc0fa061, 0x37ae0eb0700304152061, 0x36a5b2307303900cc064, 0x1d2069, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0x37561fc08003ac19a07c, 0x375610007d03c41dc0ec07403701a007c, 0x6eac1f807c, 0x1bab13809901fe07c, 0x55a07c, 0xab052024e07c830417207e, 0x6eac3fc100075837817c07e, 0xff03fc1f40f6077037817c07e, 0xff04001fe0fa07b03b81bc07e, 0x6eac1fc07e, 0x202081, 0x10e8248114086, 0x1108248114086, 0x1168248114086, 0x6520114086, 0x31c0ae04f024011e086, 0x4c8244112087, 0x648244112087, 0x648264112087, 0x1f1075834019e0b0050024411c087, 0x67824411e087, 0xf107583a01a00b80580264122087, 0x3ac19e0c90580280122087, 0x64019e0cd0580280122087, 0x126087, 0x4f826412e087, 0x7381dc0d0067832812e087, 0x67832418e087, 0x39c0eb06f034019e087, 0x6401a00a00488238118088, 0x3200d0058024411c088, 0x64019a0c90580280122088, 0x6401a00cd0580280122088, 0x6601700a004c8258128088, 0x6601b00a004c8258128088, 0xcc03e41920c1050026412c088, 0x3300c105a826412c088, 0x648264122089, 0x6c8324132089, 0x64831c18a089, 0x74832418a089, 0x74832418e089, 0xcbb652412408a, 0x1d608b, 0x6401a00b0050024411c08c, 0x8c41a00b0050024812208c, 0x6401a00cf058027c12208c, 0x33412208d, 0x1ba08d, 0xcf037817c0a004f826812c08e, 0x7381dc0d0067832818c08e, 0x7381dc0de068033c19408e, 0x67827c12208f, 0x6f833c13e08f, 0x93c17e08f, 0x7341a00cd0580280124091, 0x3300f906482d4132091, 0xc8034019e0cd058028013e091, 0x304142091, 0x788304162091, 0x21d07703781a00cf06302e8158092, 0x12a093, 0x12e093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0xda03d01780b805a82c8148094, 0x4420f407202f01700b505902b0150094, 0x2d4132095, 0x5b827c132097, 0x304142099, 0x6082e416a099, 0x7c8304172099, 0x24e0808304172099, 0x2701270304172099, 0x7c8364192099, 0x49e09e, 0x30414209f, 0x7f830417e09f, 0x7f837c19e09f, 0xd203ac1500a5, 0x7a01f00e907303901900a8, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x6082fc1720b1, 0x80830417e0b1, 0x8083c41820b1, 0xd903ac16c0b3, 0x4ca0b4, 0x30417a0b5, 0x3ec0f807b83981ac0b6, 0x7f830417e0b7, 0x1d60bb, 0x3f41820bd, 0x15509c01820bd, 0x8083fc1820bf, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083fc1f20c1, 0x8083fc1fa0c1, 0x74832418e0c5, 0x1c407203501900c5, 0x7483641920c5, 0x3741aa0c5, 0x7381dc0de068033c1940c6, 0x1d60cb, 0x3741aa0cd, 0x3f41ba0cd, 0x3e010007883ac1d00d0, 0x5220e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae161, 0x37ae179, 0x37ae17d, 0x43a18f, 0x438191, 0x440191, 0x448191, 0x452191, 0x45a191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x46219f, 0x4381a5, 0x4421a5, 0x4581b3, 0x4381b5, 0x4421b5, 0x4621c1, 0x4381c5, 0x4601c5, 0x4381cd, 0x4421cd, 0x4521cd, 0x43a1cf, 0x4401cf, 0x45a1cf, 0x4601cf, 0x4401e9, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x43a1f7, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x43a1ff, 0x4401ff, 0x4581ff, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3755b23, 0x37ae0eb07003040c2050, 0x12704001d60d806082c0132040, 0x1d60c8058028012409103881840a2048, 0x7381d60d0067832413e087, 0x7c02000f907883ac1a00c9, 0xd3706d01d60bc05c0290126034, 0x1ac8075832414009104381c40c2051, 0x197608003c41d60d8068033c19a0c905c028013209604a024010c04c, 0x6f5f3700a804c01a006a0300148080010007, 0x359029008083ac1b00c906082a013209304301c40c2051, 0x6f5f6460eb07003040c2059, 0x1bab07c03c41d60d006082e416807c, 0x6a7419c04e, 0x358e0ba05702b011405a02b0150024004, 0x6a7419804c, 0x69bc190048, 0x1ac704981680ac054, 0x3592013, 0x3592093, 0x2000f907883ac1b00d006482e0132087, 0x3ac1bc0d8068033c1920b80500264124087, 0x35380eb06402400c2051, 0x19e8cbb846015009802f8160040005, 0x4600b00380100064010005, 0xd9185802000eb070034019e0c6054024810007903801840b00380148080010005, 0x37afac9cf3038015009804001840b0005, 0xdebec8f5921000758380182061, 0x1bd7d91eb273cc0eb0700304120061, 0x6f5f647ac907582a010007d03c81c40c205f02c00e0052005, 0x1bab1550404182079030817c072029, 0x1b23d6484041d60c103081740b0029, 0x37afb23d6483ac1c00c9060821c0c2005]
def ts : List Step := [⟨0x37afb23d6483ac1c00c1048021c0c2005,46,0x4d004d000c01400198026009401100a9008c005000f00470015005800fc05500a3014005a408301050208046404e81750046022009181240198044c08a011a0238047408b811e023002640ad015902c802ac0ba0179⟩, ⟨0xeb06f032012208804381c40c2051,10,0x3a80bd016a05a0038808a010401d008d808b⟩, ⟨0xdebec8f5920eb0700304132087030817c0b8005,38,0xa080f300fc02d800a007101d600c800a800d011a00f0046003f0154028c0500106020a041007d009d02f602c408981140236047004c808b02b405640b200ab02e805e40bd0095⟩, ⟨0x6f5f647ac907583801820870308170040005,35,0x4b005c014001f405a005e809d00e40598044816902ac032c08c817002e605f004200950088048409180cc0234047004c808b02b405900b600ab02e805e406d817a⟩, ⟨0x6c8f592101075830415009103081740b0051,11,0x2740448119020a012402580a302f0023808e0159⟩, ⟨0xd9184041d60c806082a012409104381c40c205101a8078030005,22,0x3f8128006802f8058815301a0004808c8168016a03e402a816900e202280ae008200e8046c04580db⟩, ⟨0x1bd7d91eb241d60e0060821c0c2005,40,0xc6016402f805e00ca016c05500a3014004180828104013a05fc02c0150007801b001c003d008c01140be817e02f405e40890124024a047008f011801e802640ad015902c805b00558174⟩, ⟨0x6c8f4de1f00e707302c0101075838018206102e01600a2011,21,0x10d021203dc07d009502cc01f004e8169008800b8016802f005800a808b010e0238022c0558156⟩, ⟨0xdebec8f5939770e704041d60c105402440c205f02c0144052005,28,0x2ec0140077009d0146028006a81060210041c06a00aa02cc02180420095022c043808e011e0230022c0ac80ab02ac04640a98152⟩, ⟨0x6c8c49c1b40d906602f00eb06483041780b805a829013e09904882000b0029,14,0x4f00e400c203ec028005301ce028006280d9018c047808c00e6⟩, ⟨0xdebec8f5920eb07003040c2005,60,0xde001403e000900e405a40c1801101f801600760150020400d801d003c00d800e001e8046006600980220182005206040ab011902a603c80a90178026804e809a8132028604f809700cb009202b805600ad015e060009181240198047808c015402340264045815a02c805b00558174⟩, ⟨0x6c8f53b9770ff07382f0101075830412206102f81600a2029,24,0xc4027c02800ee00a802a005000d5020c040c08380d4015405980430084012a0458087011e0230022c0ac80ab⟩, ⟨0x6f5f647ac90758380182061,62,0x86010a00f001f00390169030603f00760150020400d801d003c00d800e001e804600880614014818101e405e009a013a027004d4099014e028604f80970156009202b805600ad000600040020002030802ac0ba016c02d6048c09200f501ec04000660113023c04600aa011a0132022c0ad0164⟩, ⟨0x6f5f646100075838018209004382000c205c,53,0x6402dc001c085809b01400154088815e013801ec0a1013a01d0037400780950088048409180f50200045408b010e0116059005c802a0010012c04c8002013a00bc08e0080005a02f0041802e005005480a9811902ac03300aa811b02de05600c3015a⟩, ⟨0x10007c83c41d60d00648304132087,3,0x5b407680ea⟩, ⟨0x1b2308003c41d60d006783341920c104c821c102061,20,0x18a02ec07e012f027a02900a5814900d802a8050806d012e02580500188016604580870159⟩, ⟨0x37af9e608003ac1a00cf06483041500980438160040011,23,0x4dc035014000aa01900ae80ef003c05c400580ee00d800dc00800130242047808c0153001400200258002⟩, ⟨0x1bd7d9184001d60e0060824010e061,44,0x2a201b002c00a5009c01300470172030e02800c48188031402f00418080013a0020017002d005e00a8014016f0246033008e011e0230055408d808b02b40590025809902a4054c08c815602b0061805c8002⟩, ⟨0x3647ac808003ac1920c1048821c0c2051,17,0x80018002040958083028c02dc04e00dc013a0580059011c02aa046c04580db⟩, ⟨0xdebec8c2000eb070030410e061,19,0x27005a00dc016a0274041807400e601c40c600db031604700aa811b011605680ac0186⟩, ⟨0xdebec8c2020eb07003040c2011,36,0xcc0250033806000c400f00bb80410086023802980aa01460280083010502080274017802a02460490092811c023c04600ad015902c8012c08c815602b0061804c80ab⟩, ⟨0x3647ac80b004041d60e0064830412208703081600a2029,41,0x12f00a204a405d0037007801b00608047007000f4023008000880204042008e0106028c08f80b7020a041007d009d02c002c8089011c023c04600aa811b011605640a9811902ac056005580db⟩, ⟨0x6f5f6460eb070030410e061,39,0x428087813900f601d806700d801a003e8040009d00e401d0038818f01b600a00c7018d0172048c0660113022a043808e01550236022c0ad0164009602640a90153023205580ac0186⟩, ⟨0x32ec10007c83c41d60d006783341920c104c824010c04c,9,0x16101da03a806f80de019602bc06600e8⟩, ⟨0x6c8c49c10007583241820a804c825810007902c00a4022005,11,0x31c034015b005601540038050023c04600040053⟩, ⟨0xdebec8f3cc100075834019e0cd064830415009004302000e006102f8160098005,33,0x142012602700780055015400740208027007803b80c900a0032203a000780080014048009081590096038006f80cb02a4054c0150029015e033004e811c⟩, ⟨0x6c8c2500eb05401d40d003801800a4010007,9,0x9a0038012001080200226045008e8117⟩, ⟨0xdebec8c49c10007583241820a804c825810007902c00a4022007,14,0x63806802b600ac02a819400c201400910124023c046000c0053⟩, ⟨0x37afb23cdc04001e20eb068033c19a0c906082a013209004302000c205f02c0130052007,31,0x434084813f022201ec0a781420274029c04980f00154010401e00ee032a02800c880e8022a0458087015901c0037c0658152005202bc0660095⟩, ⟨0x37afbabd3708742000eb068033c18209f04301840be02900c8038010007,21,0x160032006c038005c021a024c09e80f5022c043807000df019602bc0a901530232033004a80ef⟩, ⟨0x37afb2308003ac1c00c104802000c205c,49,0x25003e0074050005502bc02700a10197002e006801b8196003000000c98044024004840918024011605640b2004b013200c00a90153023205580b7815800540274017811c010000b4041802e005202bc0c800cc02b4055408d8186⟩, ⟨0x37af9e608003e41e20eb068033c19a0c906082a012008602c0130040005,26,0x34805500c8007803d007902e2002c0360137027600dc0098147028606440af012102a4054c0050008009600a405780cc⟩, ⟨0x6f5f6479e608003c41d60d006783341920c1054024010c0810308160098005,28,0xde001403d8011001804f002c014c02a201b005080a500da025805001990010002808a810e023c04600ac804b005400a405780cc⟩, ⟨0xdd5e79823010007c83c41d60d006783341920c1054024010c0810308160098007,19,0x29c07800f101540260050814d029400680a10143032205780a90153005400a405780cc⟩, ⟨0x37afb23cf304001d60d006783341920c1054024010c08103801840b004c,50,0xb100c300aa0324085809c00f601e40a2813c025e028802c014c029604400a8806c0142028c052805300da0258050019b003000000cd0121022a04580870024023c04600ac804b0060037c06f00cb02a4054c0150029015e033004e811c⟩, ⟨0xdebec8c2000eb0700304120061,42,0x6b00b001a60434084807b027804f4093014c0292024004881980338020c040009d005c00b4017802902de03d808a8116021c04700aa811b0132022c0ad015902c804640ab0158030c02bc0c800cc⟩, ⟨0xdebeb202000f9075834019e0c906082a013209304881840be05c02c0130030005,44,0x6205a804f0040007c00d4006003b021201bc0af80d5021a01ec03d00f2012404f409d8136026604b409700c401da03a80660115022c04380ab8153023205580ac00e001be037806d808002aa046c04a80c6⟩, ⟨0x6b201d60cf066832414009a04b0244110079030817c072029,10,0x4900d5025a03b80278050023c04600ab0158⟩, ⟨0x7a03ac1820b50540264126088,10,0x9700e5018a03a407e80f50226037c06f00e1⟩, ⟨0x3f41d60d0060824c12204c,3,0x1dc08080db⟩, ⟨0xdebec8f590100075834019e0c906082a012609104001a00c205f02c0130040005,30,0x2b81a000b60278030819f01400678063000f001c048409200f501ec0400025811902ac056007000df01b6023c04001550236028c0d08159⟩, ⟨0x6f5f59010007c83ac1a00cf064830415009904982440c205f02e0160098004,49,0x5a02ce0278020003e006a00ec084806f02be0354086807b00f403c8049013d027604d8099812d025c031007680ea01ea03d808000cc022a04580870157006005480a9811902ac056007000df01bc036c04001550236025401c80c6⟩, ⟨0xdebec8f590100075834019e0c906082a013209304882000d006102f8160098004,27,0x15c0d0005b013c01840cf80a00346031809200f501ec0400025811902ac056007000df01b6023c04001550236028c0d08159⟩, ⟨0x37afb2308003ac1c00c906081c40c2020,69,0x5600ae03e00b100d200aa04c403d00f201b4050009d01350264049c06a019701aa005c011001a006e069000001a2012a0110090812301ea03d80800116021c009004581640060038006f80de01c2032c057819002a4054c06600db011e05640ce808700a4047408b804b023205580ac009901060214040008202b406180aa811b⟩, ⟨0x1bd7d9184001d60e006483040e2061,38,0x950130017c030806300d501d800d801d803c00d800e001e8046034a03400400083010402140aa811b0116056806f80de019602bc0c8015202a604640ab0158030c033006d819d⟩, ⟨0x6b2039c0eb06301840be051,9,0x83021a021004a8116021c055408d808b⟩, ⟨0xd91eb203f81ce0e6070032016008003ac1c00c906082c012609103081600a204c,36,0x1ae02980358069014001b804c00430088069c01c003701900318066811f018201ec03d00a101a006840400112022a04380aa811b0116054c08c815602b0036c0478159⟩, ⟨0x1babd37087433011808003ac1a00cf0648304126091030817c052020,36,0x18c031002100fe00ba03fc05480aa02d40104020003e0076035406a0093012a03d407b01000228045808c010e02ae055408d81530232038006f80e301b604f40a4014d⟩, ⟨0x1b230cc03c41d60d0064830413209604a0244102061,9,0x9602ca028006280c2018803180ac80db⟩, ⟨0x33cc2aa0e004602000c105802a014009802c0080010005,6,0x32006a02e2004c01b8153⟩, ⟨0x1bd7d9184001d60e006483040c2020,70,0x5100ca013002a807880d1017e034c06a00cf01aa006800001ab004400dc0d500440352048408a8116021c009008f01180096026401800df01bc036c0478159025e05100418081035004dc0a3812b028c04f40a1013b0294050c04e008b01b802740d3011c033a032c057819002a4054c08c815602b003300b2012302b4055408d8186⟩, ⟨0xdebec8c2000eb0700324182061,25,0xec006c00f0035006c007000f402301ac026e051c04e00dc013a069808e011e0230022c0ad00af0320033006d819d⟩, ⟨0x6f5f6461000758380182061,27,0x2700a180dc00fa020004e807200e801c40d6819d0238055408d808b02b4038806580af032005480a9811902ac05600c300cc⟩, ⟨0x1b23d640a402f010107583241820a804c824410c071030817c0b0051,33,0x570340016c04f006102ee028007680c602c603d407b0100023c04600558052023a045c02580a30342020806580af02a4054c08c815602b003300458159⟩]
def os : List (Nat × Nat) := [(378,0x37afb23d6483ac1c00c1048021c0c2005), (379,0xeb06f032012208804381c40c2051), (380,0xdebec8f5920eb0700304132087030817c0b8005), (381,0x6f5f647ac907583801820870308170040005), (382,0x6c8f592101075830415009103081740b0051), (383,0xd9184041d60c806082a012409104381c40c205101a8078030005), (384,0x1bd7d91eb241d60e0060821c0c2005), (385,0x6c8f4de1f00e707302c0101075838018206102e01600a2011), (386,0xdebec8f5939770e704041d60c105402440c205f02c0144052005), (387,0x6c8c49c1b40d906602f00eb06483041780b805a829013e09904882000b0029), (388,0xdebec8f5920eb07003040c2005), (389,0x6c8f53b9770ff07382f0101075830412206102f81600a2029), (390,0x6f5f647ac90758380182061), (391,0x6f5f646100075838018209004382000c205c), (392,0x10007c83c41d60d00648304132087), (393,0x1b2308003c41d60d006783341920c104c821c102061), (394,0x37af9e608003ac1a00cf06483041500980438160040011), (395,0x1bd7d9184001d60e0060824010e061), (396,0x3647ac808003ac1920c1048821c0c2051), (397,0xdebec8c2000eb070030410e061), (398,0xdebec8c2020eb07003040c2011), (399,0x3647ac80b004041d60e0064830412208703081600a2029), (400,0x6f5f6460eb070030410e061), (401,0x32ec10007c83c41d60d006783341920c104c824010c04c), (402,0x6c8c49c10007583241820a804c825810007902c00a4022005), (403,0xdebec8f3cc100075834019e0cd064830415009004302000e006102f8160098005), (404,0x6c8c2500eb05401d40d003801800a4010007), (405,0xdebec8c49c10007583241820a804c825810007902c00a4022007), (406,0x37afb23cdc04001e20eb068033c19a0c906082a013209004302000c205f02c0130052007), (407,0x37afbabd3708742000eb068033c18209f04301840be02900c8038010007), (408,0x37afb2308003ac1c00c104802000c205c), (409,0x37af9e608003e41e20eb068033c19a0c906082a012008602c0130040005), (410,0x6f5f6479e608003c41d60d006783341920c1054024010c0810308160098005), (411,0xdd5e79823010007c83c41d60d006783341920c1054024010c0810308160098007), (412,0x37afb23cf304001d60d006783341920c1054024010c08103801840b004c), (413,0xdebec8c2000eb0700304120061), (414,0xdebeb202000f9075834019e0c906082a013209304881840be05c02c0130030005), (415,0x6b201d60cf066832414009a04b0244110079030817c072029), (416,0x7a03ac1820b50540264126088), (417,0x3f41d60d0060824c12204c), (418,0xdebec8f590100075834019e0c906082a012609104001a00c205f02c0130040005), (419,0x6f5f59010007c83ac1a00cf064830415009904982440c205f02e0160098004), (420,0xdebec8f590100075834019e0c906082a013209304882000d006102f8160098004), (421,0x37afb2308003ac1c00c906081c40c2020), (422,0x1bd7d9184001d60e006483040e2061), (423,0x6b2039c0eb06301840be051), (424,0xd91eb203f81ce0e6070032016008003ac1c00c906082c012609103081600a204c), (425,0x1babd37087433011808003ac1a00cf0648304126091030817c052020), (426,0x1b230cc03c41d60d0064830413209604a0244102061), (427,0x33cc2aa0e004602000c105802a014009802c0080010005), (428,0x1bd7d9184001d60e006483040c2020), (429,0xdebec8c2000eb0700324182061), (430,0x6f5f6461000758380182061), (431,0x1b23d640a402f010107583241820a804c824410c071030817c0b0051)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 378 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x267132c95049624a124888441f209103c81c3e71cd8e447203711a60d2868e34319a8cc06443201828ab855826a11f08143e61ee0ea86d43621a40d186843341820bf85f828613b09b84901f80f507703481960c8063024c10007603400e406a0280138098026003 else (if page<2 then 0x4e6a72d3929c74e2a70d3809ba4dc26c534c9594aaa54d29c93a49123491a28c945c22dd16a8a7438a1710a482c40720310168093f61f5cf9e7cd3d21e3ced87693af1d48e586653319984cb264b3251918c8663c3131890c465a62bb155caa65422a093a89a44cf else 0x6b8359dac6d5c69cb4bda4ad1f68f3461a12d0167a33c59decc6662330997ecbe65ab269930c9164832398dec6e636b1798bac2260f30657e4bef5d4addd6c2b575aaad515ecaf05762bad5a8ad3568ab394eca64529a90147ca3d51ca8cd424a10506a7713a89cf)) else (if page<4 then 0x84241ea0db06782ec12608f04281dc0d203afdc7ec3e85eeef717b33d8de5ef26792bc91e3ef167793b35d74eb87563aadd54ea8753ba99d36e8373ab9c5cdce6371f38e5c5ae2a711b865c2ee076f4379dbccde16e53701b7adba6d73675b06d826bd35e5aecd75 else (if page<5 then 0x9c7ce327173889c34e166e536d9b64d4269f34d9994cc6661328993cc9a64b31e98ecc7263731a98ccc4e5ff2f1962c95e47b23090dc85e4151fc8fbc7da3eb1f28f8c7c23df1e18ecc7022d31538a8450a20f10087b43ba1d50e6872c38e1c50e186542fa17b0af else 0x2bf95faafc57debe75eeaf2d742b9d5c2aded69eb4d57dabdd5caad7560aafd572aa7538a9b5446a17503a7ed3da9cf4d7a39d16e869429a14509e84b41aa0c505a7fd3ed9f1cf827bf3dc9edcf6a7b33c79e04efe77d3bd9de4eee755390))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5182 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5182 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5182 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5182 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 26, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5182 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 346) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg346 : ∀ k : Fin 2, 5182 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 5241 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (346+k.val)-5182) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 348) : 5182 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5182) := by
  have h := origin1Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5182 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-5182) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5182+(i-5182)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-5182) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg348 : ∀ k : Fin 3, 5306 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 5370 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (348+k.val)-5306) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 351) : 5306 ≤ seedRef (i) ∧ seedRef (i) < 5370 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5306) := by
  have h := origin3Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5306 ≤ i) (hi : i < 5370) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-5306) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 5306+(i-5306)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-5306) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg351 : ∀ k : Fin 4, 5370 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 5424 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (351+k.val)-5370) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 355) : 5370 ≤ seedRef (i) ∧ seedRef (i) < 5424 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-5370) := by
  have h := origin4Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5370 ≤ i) (hi : i < 5424) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-5370) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5370+(i-5370)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-5370) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg355 : ∀ k : Fin 13, 5424 ≤ seedRef (355+k.val) ∧ seedRef (355+k.val) < 5567 ∧ seedMask (355+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (355+k.val)-5424) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 355 ≤ i) (hi : i < 368) : 5424 ≤ seedRef (i) ∧ seedRef (i) < 5567 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5424) := by
  have h := origin5Pg355 ⟨i-355,by omega⟩
  rw [show 355+(i-355)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5424 ≤ i) (hi : i < 5567) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-5424) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5424+(i-5424)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-5424) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg368 : ∀ k : Fin 10, 5567 ≤ seedRef (368+k.val) ∧ seedRef (368+k.val) < 5629 ∧ seedMask (368+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (368+k.val)-5567) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 368 ≤ i) (hi : i < 378) : 5567 ≤ seedRef (i) ∧ seedRef (i) < 5629 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5567) := by
  have h := origin6Pg368 ⟨i-368,by omega⟩
  rw [show 368+(i-368)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5567 ≤ i) (hi : i < 5629) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-5567) := by
  simpa only [show 5567+(i-5567)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-5567) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5629, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs351 : i < 351
  · by_cases hs346 : i < 346
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs348 : i < 348
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs355 : i < 355
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs368 : i < 368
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
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State7]
  by_cases h : i<5629
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5629 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5629) hj
    change Sat f (wantedMask (i-5629))
    rw [q]
    exact outGood f good _ hj
