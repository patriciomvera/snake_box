import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x9002800c004, 0x6c9358e0ba05702b011405a02b0150024004, 0xd3702e815c0ac0490228024004, 0x10e004, 0xcbb0248114004, 0x6520114004, 0xe005, 0x6f5c08802400a0030010005, 0x36460eb05400d406002900c8030010005, 0x36460eb05400e006a0300148030010005, 0x37afb2308003e41e20eb06082c01500a0040010406a0300148080010005, 0x6c8c2500f007582a007003001780a4010005, 0xc8044012005, 0xcdd02601240900148048012005, 0x148064012005, 0x4401a005, 0x9401a005, 0x26409a01d007803801a80a4028005, 0x6402a005, 0xd402a005, 0x12805401a007003001680a4032005, 0x1a80a404a005, 0x9a02d007603801b80d4052005, 0x1b23cf303ac15009803880d4060005, 0x112831814c096047022010e006, 0xf806402e007, 0x4400600200088038018008, 0x8800bc05202000f8044018008, 0xd656a7419c0300100044018008, 0x46007002000c8058028008, 0xdd5e9b823010007c83ac1b40c105c02c41500a004901f80800290100064028008, 0x46006e035010007c032008, 0x9402a00d003801800a4048008, 0x364612807582a00ea03801800a4048008, 0x1d600b, 0x6f5c0b803c010006802800c, 0x6f5c0b803b010007c02800c, 0x6f5c0c205b01d808002800c, 0x7a00d, 0x11a00d, 0x353a22107583701a000d, 0x8f02780bc02000f806802c00e, 0x11e00f, 0xcbb0240114010, 0xca483ac120010, 0x2080c4052011, 0x30814409a011, 0x30814409e011, 0x3881840a2011, 0x6c93592013, 0x1b807c032017, 0x4f807c036017, 0xca483ac130018, 0xcdd65dc130018, 0x66e0130018, 0x1c80dc052019, 0x2080e4052019, 0x12700e4052019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x47817e08f02f008003e01a, 0x16c03e01b, 0x16c07601b, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x3f80fc06e01f, 0x19b808f024411e08702f016c07c020, 0x3081640a2021, 0xca483ac150028, 0xcf466e4150028, 0x6798150028, 0x2080c405a029, 0x2080c405e029, 0x33ce0eb03880e8062029, 0x388104062029, 0x1a140758104062029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x35959e707580e805c02c, 0x1a1405702b005c02c, 0xaa807a02d, 0x3f81c40de02f, 0x3881b40a2031, 0x162031, 0x34dc0ba05a02b8158034, 0xcf383ac168034, 0x4ca034, 0x10407a035, 0x34dc0c105f82b013e036, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0xd21685416c036, 0x9c407a039, 0x19e612702a0130039, 0x172039, 0xd37690417403a, 0xd65690c17403a, 0x7a03b, 0x3e81ec0b603b, 0x359217c07e02000fe06c02e01640ac03c, 0xbe03f010007d03d01b00b803c, 0xdd585f01f808003d01d00b803c, 0x1a6e13802e815c0ac03f81f407e03d, 0x15509380fa03d, 0xbf03f810007f03d01b80bc03e, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0x15507002000c105c02c0140040, 0x1a6e0e004001d60be05e02e0140040, 0xe004001820be05e02e0160040, 0x4e2040, 0x6082e4142041, 0x6082e4162041, 0x18a045, 0xeb06602c01400910438138098048, 0xd4e69b4190048, 0xd6569bc190048, 0x3081640a2049, 0xeb06e034019a0a0048823811004c, 0xe603b01b80d0066832811804c, 0x1a9d07583701a00c9050024411c04c, 0xfd075834019a0b0050024812204c, 0x6a743980eb06e034012204c, 0x3980eb068033413604c, 0x3980eb068033417a04c, 0x7301d80d0066832818804c, 0x353a1cc075834018804c, 0x6a744420eb06a034019004c, 0xd656a7419804c, 0x30814409e04d, 0x3881840a204d, 0x6b2b4da0ce06401840a204d, 0xd656a7419c04e, 0x3881840a204f, 0x3081740b2051, 0x30817c0b2051, 0x4081840b2051, 0xd4e84001d609103e01c40c2051, 0x69bf2900eb04881c40c2051, 0x1d60ce06401c40c2051, 0x1a2051, 0xd6481680ac054, 0x1ac906b03500ac054, 0x1d60c804c01e40c2059, 0xdbee6e01d60c105c82d40c2059, 0x1b2059, 0x3f81f40f605b, 0x1bab13809900f805b, 0x1b605b, 0xd9184001d60d0058024810c070, 0x6c8c3e01000758340160070, 0xdbf6c8c1e0070, 0x1e2071, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0x37561fc08003ac19a07c, 0xab052024e07c830417207e, 0x6eac1fc07e, 0x9c01fe07f, 0x10e8248114086, 0x1108248114086, 0x1128248114086, 0x6520114086, 0x118835c19e0c6053027c110087, 0x648244112087, 0x31c112087, 0x7381dc0d00678328112087, 0x1f1075834019e0b0050024411c087, 0x1d60d806783341920b8050026411c087, 0x4f824411e087, 0x67827c11e087, 0x31c11e087, 0x3ac19e0c90580280122087, 0x64019e0cd0580280122087, 0x1d60dd0678324122087, 0x6b827c12e087, 0x67832418e087, 0x6b832418e087, 0x6401a00a00488238118088, 0x2000f107603a01a00b00500244118088, 0x3200d0058024411c088, 0x64019a0c90580280122088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x8741dc0eb068033c124089, 0x74832418a089, 0xcbb652412408a, 0x1d608b, 0x8c41a00b0050024812208c, 0x33412208d, 0x17a08d, 0x1ba08d, 0xcf037817c0a004f826812c08e, 0x7381dc0d0067832818c08e, 0x67827c12208f, 0x6c01e00b105702b0150090, 0x7341a00cd0580280124091, 0xc8034019e0cd058028013e091, 0x304142091, 0x788304162091, 0x44a0f206d03581a8092, 0x12a093, 0x12e093, 0x6c93592093, 0x6601b00b8050026412c094, 0x8941ec0de06c035c18c096, 0x304142099, 0xfa077036c1a00cf066831813e09a, 0x49e09e, 0x1c008003041780b805b82c014009f, 0x30414209f, 0x6f835c19e09f, 0xe004001820be05e02e01600a0, 0x6082e41620a1, 0x1ba0a1, 0xd203ac1500a5, 0x34c0e605b02b81500a7, 0x7b82fc16e0a7, 0x4b20a8, 0x1d60ad, 0x1d60af, 0x2000f907b03c41d80d806803241700b0, 0x7c02000f107703b01a00b0, 0x4ca0b4, 0x7c83041720b5, 0x30417a0b5, 0x7c83041720b7, 0x7c83dc1ae0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x1d60bb, 0x15509c01820bd, 0x7201d00d8068032418c0c4, 0x74832418e0c5, 0x6a83341920c5, 0x1c407203501980c5, 0x3d41aa0c5, 0x6b833c1920c7, 0x7c83c41d20c9, 0x1d60cb, 0x3741aa0cd, 0x3f41ba0cd, 0x3e010007883ac1d00d0, 0x7c02000f107703b01d00d0, 0x7f83e41ee0d7, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x36fe0eb, 0x36a60f2, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae11f, 0x37ae129, 0x37ae135, 0x37ae17d, 0x37ae17f, 0x438191, 0x440191, 0x448191, 0x45a191, 0x438199, 0x440199, 0x450199, 0x46219f, 0x4421a5, 0x43a1a7, 0x44a1a7, 0x4381b1, 0x4421b5, 0x4401c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x44a1c9, 0x4381cd, 0x4421cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x45a1cf, 0x4601cf, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x44a1f9, 0x4501f9, 0x4421fd, 0x4501fd, 0x15509c04c824e, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x1acb, 0x3755b23, 0x1b25, 0x22908003e41d60d006482c4150090, 0x1b2308003ac16009204802180c2051, 0xdebec8f59229008003ac1820a804c81840b2051, 0xd4e88841f20eb06803201780b805a82a0098034, 0xdebec8f593a6e08003ac1820b8054026012006102c8144052005, 0xd91eb2753b9b808804001d60c904c02400c205902880c0010005, 0xd4e87382200eb068032410e0300100044010005, 0xd91eb2452027012707e02000f907a83ac1d00d805401580a80300148064010005, 0x1bd7d91eb2452024e08003ac1820b805882a012006102c8144052005, 0x1b23d4e84402000eb06483041700b004381840a20290100044010005, 0x6f5f6479e707582a00e206102d80e00600290100064010005, 0x6c8f5939e7148096049c2250da04001f20eb07403601820b805201580a8034]
def ts : List Step := [⟨0x6f5f647ac9d4ee79c52024e08003e41d60d806803241820b805802a010006102b01500600290100064010005,22,0x6d0028001400200a38070028603a006d812d02340458094812801e4026004c81460206037801c808f⟩, ⟨0x3757a9d11085f02000eb068033410006c02e016c07600d,7,0x19803200f5013e00a00978063⟩, ⟨0xdebeeaf53b9e7cbb84001d60c906082e016008703881840b605902880c4052014,35,0x10001e80d6018a01bc03681230236052407580b4007e00940380082010c0150025804c0108021c084810c01f803cc08280fe026804000470089011001140450139⟩, ⟨0x7201d00d80680324188087,3,0x2a405d00ec⟩, ⟨0x37afb23d64ea773cf97714809382000eb06483041700b0054021c0c205902880a4010005,58,0x4a0067014203d404f80f80050009807780cc000e03c0039814b002a026c0a380e801b604b408f811e023404580978129025003840790098013205280a4010c01f203f407d810301bc023809d00930110011404500cf0024027801e0096011e00ec01d0035027c04d0080013b⟩, ⟨0x1bd7d91eb2753b97714809382000eb06483041700b0054021c0c205902880a4010005,3,0x4cc099014c⟩, ⟨0xdebec8f59229012704001d60c105c02a012006102c8144052005,20,0x29a00ac0a2813d0288041c05f8045001a033c0188134020004dc03b0140027c01dc09c813b⟩, ⟨0x3647a9dcbb04402000eb06482a014009f04902400c205902880c0010005,45,0xdc01ba034406200a701ae02cc06600d301dc02f407b007d010004ac08a8118024204940930124024602b805a00820132050800e000f005c00c0053002b017c038005f80fa01fa03f007f0103011c024c0228139⟩, ⟨0x353a0eb06482c415009f04801c40c2051,19,0x31409100ae0168029808c80860058031c04380300134037c07000bf01f803cc0470139⟩, ⟨0xdebec8f593a9d08003ac1920b805882a014009f04c02400c2059028807c010005,55,0x1ac04a004300b8028404f80e701f003bc06600f00296047c052011e013804a409400e801d203dc079009902a004b809800960278023c04f003b007400f001a814f0266050402a8107021a02fc07c80fd01f603f008181340200023809d009301120228067813b⟩, ⟨0x37afb23d4ee5dc2000eb06483041700b0054027c10e071030816c0b20510148064010005,23,0x474093006d018a00e005700b4028c02180a5008701f803cc08280fe011c04e802280d6026604c80090139⟩, ⟨0x6f5f647ac914804001d60c105c02a012006102c8144052005,61,0x5c0064039c00e80cc007003c003680e802960474096811f025804a407080f2013002640a90096011e027801d803a007800480998035026400ac0a2813d02a2035802100d4029c01d809b8140001a041c08400bf01fa03ec081810501fc04d0080008e0126011403b8031019e04f809c813b⟩, ⟨0x37afb23d648a402000eb06082e015009003081640a2005,40,0x176047c05e00b40252049c07900860130026402a809e005e00c00a0803c001800ac03b0137014c00d809900ff008c011c0240153020e02fc07e0100020602380498077019e04f809c813b⟩, ⟨0x6f5f647ac9d3709381e00eb05402600c205901800a4040005,26,0x308025026a0040028808f0040002c01d803a0024003800a003600be04cc07f810a01be0380075004e0132040c08200fd⟩, ⟨0x6f5f647ac912703c01d60a804c02440c205902880c0052005,18,0x998146011e04c801c803b0074003805f00340118055405f8045019e0264081813b⟩, ⟨0x353a0eb0680324140091047021c09c04c,4,0x16401e80430139⟩, ⟨0x1bd7d91e9b84c810007c83c01d60c105c02c41500a004902000c205e02e016c05202000d0064018005,31,0x1a80298094014401a004a801e00bc00e00058051026a01480308023004a0420085010d01be0380075010501fc04e802a8099020600380090096⟩, ⟨0xdebec8f593a6e08003ac1a00c906082e01620a804f826012208003081780b8059014808003e005,45,0x6e00b4047001b80380222008005b0010004e056001f00ad0150023c04f00a601ca00ec01d003c001c02f802b0058006c04c800b813301fe042806f80e001d402fc06780ca00aa013804c80cb0206041007e813b⟩, ⟨0x1bd7d91eb242000eb06483041700b1054026012206102c8144052005,38,0x7880c50120048c07a00a400f4055c01d803a018c00d00410086011804dc0ac80bf01f803cc04700890110011404500cf0194021c04200990206035002101560196015409c813b⟩, ⟨0xdebec8f59210007583041700b1054026012206102c8144052005,42,0x5500b60246043c09f80a601ca02f802b0132002e04cc06080ff01040278063007600ea0244046815a01a8055804200990196015406f80e001d402fc07e00f30202040c0470077019e032809c813b⟩, ⟨0x6f5f647ac912704001d60c906082e0150098048821c0e206102c8144052005,16,0x238044403680b9009801d00ab0084010e026808280fe00ee03280ad80a8⟩, ⟨0x37afb23d64e6e049c10007583241820b8054026012206102c8144052005,25,0xaf017002ec088811f025604a40790098013205700540103011c024c0ad80a6017c04c806780bf013c00f001b013b⟩, ⟨0x37afb23d64e6e049c10007583041700a804c02440e206102c8144052005,25,0x11c00da044402600b10104055804680840134041407f00ca02b6029805f0132019e02fc03a815d00ee040409c813b⟩, ⟨0x1bd7d91eb2737024e08003ac1820b8054026012206102c8144052005,36,0x1560110042806c00f8036006180c201800474090812c025002600af007502ba023c053003b007402f801b0132021202fc080808e0112011403b80cf0194056c09c813b⟩, ⟨0x1bd7d91eb2449c10007583041700a804c02440e206102c8144052005,20,0xda046c02600a402ac057004d00bf020a03f806780ca02b601d807f813302be01dc09c813b⟩, ⟨0xdebec8f59224e08003ac1820b8054026012206102c8144052005,24,0x18601f004180c00242021809601280160026004b816000ec04dc07f813302be023803b80cf0194056c09c813b⟩, ⟨0x6b2737010007583401920c105c02c015009f04c02440c20590270130090006,34,0xc00dc016602d406a80cc0238045c07a01110220043803f00c800f002e004b0074015a02a004780a6007600e805f00360264038005f80fa01fa033c065013b⟩, ⟨0xd6484001d60c906082e01600a804f826012207103081640a2006,19,0x44005280c901600208043013701fe04cc0b10084010e02fc0470077019e032809c813b⟩, ⟨0xd91eb242000eb06483041700b0054027c13009103081640a2006,11,0x44405c012b015a02a004c009702c60238067813b⟩, ⟨0x1d60c8058028012409103881840a2048,24,0x102043c07a00b100f203200608074011a021004380fb01e6023803a8101014c02f8099013301fe01d805f8139⟩, ⟨0x6f5f647ac908003ac1820b8054026012206102c8144052005,31,0x30c03e008501800484055812c025002600b280ad014c02f8099013301fe01d803a816401a805840ad80bf0202023803b80cf000c032809c813b⟩, ⟨0x1bd7d91eb2452010007583041700a803081640a2005,36,0xf8020c0618121010c02dc09400b001e40388065809e013202a001e008c00ec04dc053003601fe0118023804802cc03280aa00bf01f603f00800103011c01dc09f0139⟩, ⟨0x6f5f647ac907582a013009003881840b205101c00c0052005,17,0x8f028c00ec01d0133006a04c80158030017e011400680cf006204d0080013b⟩, ⟨0x6c8c4ca12807583041720a801800a4010005,8,0x9e027401000e4002a038c02c0060⟩, ⟨0x1b23d3703ac1820b905402400c205901800a4010005,14,0x4800f00ac00ac0490132026603fc06f80e001d402fc0810060⟩, ⟨0x1bd7d91eb2753a10007583241820b9054028013e09804801840b2051018007c010005,19,0x1700730032013c007401e0012006a04cc0a78141020e042009a0100008a033c030013b⟩, ⟨0xdebec8f59210007583041720b1054026012006102c8144052005,23,0x1d80b5813702d4010806a013102d201c003900d900aa042808280fe00ee003406780310268040009c813b⟩, ⟨0x1b23d3709381d60c105c82a012006102c80a4010005,14,0x380131005a038c0158092026404cc0b500ff017e041407f0102⟩, ⟨0xdebec8f59224e07583041720a804c02400e206102c8144052005,17,0xe4013c038c01e0131006a01c0015804c02d000c005f810501fc04d00800060⟩, ⟨0x1bd7d91eb273ce24e0e704001e20eb06803241820b905802a013009004382000c205901800a4040005,25,0x570014039004f003c00e200d4038002b026205080b48107021402fc08280fe026e05b400680cf006204d0080013b⟩, ⟨0xdebea7449c1cc07581840a20310148044010005,14,0x3801500260160098807300e00200016800f005c041407f008e⟩, ⟨0x37afb23d64e79c49c10007583241820b9054026012006102c8144052005,44,0xa001240250070002c04c402e005701c60398072009e007800d4015817002de042c05f810501fc01140450060027a04dc0b6800d019e00c409a01000132040c09081280244049c04c016e02d8023809c813b⟩, ⟨0x1bd7d91eb2449c10007583241820b9054026012006102c8144052005,22,0xb8002b028204c80998171020e02fc09b816d001a033c018813402000484094009802dc05b0047013b⟩, ⟨0xdebec8f59224e08003ac1820b9054026012006102c8144052005,11,0x1d80b9016d00ee003406780310268040009c813b⟩, ⟨0x6f5f757ac9cf384001d60c904f826012008703881840b205101880a403e005,32,0x292048c0478024018a00ec01d0012015c02d001a8082010c00ac02580540108021c018010c017e03f00798134020002380440045011404dc07f8139⟩, ⟨0x7381d60d0067832413e087,5,0xc5015c02d007e00f3⟩, ⟨0x1bd7d91eb273ce10007583241820b9054026012006102c8144052005,38,0x2e00e60064027800e803c002400d4015802f010c05d40910127013005d00b5813701fe042005f808e02740114030000d006204d0080013d02d8033c02100d601a805cc09c813b⟩, ⟨0xdebeb273700eb06082e413e09804801840b8059014808003e005,34,0x28805d00a4018807300230048006c0190033013c003c00e803c002400ac01b0132020e042006f80e001d402fc08280fe00c0003406780310268040009c813b⟩, ⟨0x6f5f647ac908003ac1820b9054026012006102c8144052005,12,0xec05d807f813302ee010806a01730110011403b8139⟩, ⟨0x37afb23d6484001d60c105c82a013009003081640a2005,39,0x2ec08f80bc016804a409380f2010c026004c8055013c00bc0180141007800300158076026e029801b013201fe0118023804802f0041c05f80fc0200040c047009300ee033c09c813b⟩, ⟨0x6f5f647ac912703ac1820b1054026012206102c8144052005,3,0x5580658055⟩, ⟨0xd91ea742000f107583241600a004902440c2051,15,0x20c04100860172044405800a80256025c071009a01f603f00470139⟩, ⟨0xdebec8f593a6f14809382000eb064830415006102c8144052005,33,0xa0013c0194083003b007801ec01a00690104023004580540108055804c817b026e0430081810501fc0238044008a019e03280bd017902ce04f809c813b⟩, ⟨0x6f5f647ac914809382000eb064830415006102c8144052005,34,0x26813500420184008801600b2016c03800e6002a04c404f005601c600f0009000e012400d809980ff02f8042808580df01c003a808280fe020404f80300167⟩, ⟨0xdebec8f5939e707582a013009103881840b205101c00c0052005,9,0x8f028c00ec01d000e0068023007f8045⟩, ⟨0x6f5f647ac907583041720b1054026012206102c8144052005,20,0x118015805f00920264005c099817e0132032c02a80df01c003a805f81030204033c030013b⟩, ⟨0xd91ea742000eb06482c014009f04902440c2051,14,0x8800a5019202c004100860108021c04c817b017e040c0470139⟩, ⟨0x37afb23d648a402000eb064830415006102c8144052005,29,0x5b01cc00c804f001d007800480070036026603fc09b8180008403500be810801be03800750045019e0180065017f02f2059c09f013b⟩, ⟨0x1bd7d91eb24520100075830415006102c8144052005,43,0x2ac0568085008201f000f80c3001c0300090803600b601580960128026603980720098012e03fc04f016500ec01d4048818102fe042006f80e001d40404047004500ee033c065017902ce04f809c813b⟩, ⟨0xdebec8f59229008003ac1820a803081640a2005,19,0x5ec065809900ec04dc04600ff008c01200c100ca02f2059c0818077019e04f809c813b⟩, ⟨0x7c02000f907883ac1a00c9,2,0x7b00f2⟩, ⟨0x6f5f647ac914804001d60c105401840b2051,61,0x29007c006402000c600540314078809001e801f0041008600580210043803001320610000809e007600e801e01200250048c03b01370068028c0520002000000100028003030604f806780310212037c07000ea017e03f00798022020604d00800138026c04040470089008a01dc09c813b⟩, ⟨0x32ec10007883ac1b00d006783341920b8050026411c04c,20,0x1da03d8062807f0254048809081140224044c06800cd019c02f805300ac017e03ec07e00f3⟩, ⟨0xd91e5d822010007583601a00cf06683241820b804c81c00980290100044018008,14,0x8e812c00da02600168055003400a80c3010501fc026408180d2⟩]
def os : List (Nat × Nat) := [(328,0x6f5f647ac9d4ee79c52024e08003e41d60d806803241820b805802a010006102b01500600290100064010005), (329,0x3757a9d11085f02000eb068033410006c02e016c07600d), (330,0xdebeeaf53b9e7cbb84001d60c906082e016008703881840b605902880c4052014), (331,0x7201d00d80680324188087), (332,0x37afb23d64ea773cf97714809382000eb06483041700b0054021c0c205902880a4010005), (333,0x1bd7d91eb2753b97714809382000eb06483041700b0054021c0c205902880a4010005), (334,0xdebec8f59229012704001d60c105c02a012006102c8144052005), (335,0x3647a9dcbb04402000eb06482a014009f04902400c205902880c0010005), (336,0x353a0eb06482c415009f04801c40c2051), (337,0xdebec8f593a9d08003ac1920b805882a014009f04c02400c2059028807c010005), (338,0x37afb23d4ee5dc2000eb06483041700b0054027c10e071030816c0b20510148064010005), (339,0x6f5f647ac914804001d60c105c02a012006102c8144052005), (340,0x37afb23d648a402000eb06082e015009003081640a2005), (341,0x6f5f647ac9d3709381e00eb05402600c205901800a4040005), (342,0x6f5f647ac912703c01d60a804c02440c205902880c0052005), (343,0x353a0eb0680324140091047021c09c04c), (344,0x1bd7d91e9b84c810007c83c01d60c105c02c41500a004902000c205e02e016c05202000d0064018005), (345,0xdebec8f593a6e08003ac1a00c906082e01620a804f826012208003081780b8059014808003e005), (346,0x1bd7d91eb242000eb06483041700b1054026012206102c8144052005), (347,0xdebec8f59210007583041700b1054026012206102c8144052005), (348,0x6f5f647ac912704001d60c906082e0150098048821c0e206102c8144052005), (349,0x37afb23d64e6e049c10007583241820b8054026012206102c8144052005), (350,0x37afb23d64e6e049c10007583041700a804c02440e206102c8144052005), (351,0x1bd7d91eb2737024e08003ac1820b8054026012206102c8144052005), (352,0x1bd7d91eb2449c10007583041700a804c02440e206102c8144052005), (353,0xdebec8f59224e08003ac1820b8054026012206102c8144052005), (354,0x6b2737010007583401920c105c02c015009f04c02440c20590270130090006), (355,0xd6484001d60c906082e01600a804f826012207103081640a2006), (356,0xd91eb242000eb06483041700b0054027c13009103081640a2006), (357,0x1d60c8058028012409103881840a2048), (358,0x6f5f647ac908003ac1820b8054026012206102c8144052005), (359,0x1bd7d91eb2452010007583041700a803081640a2005), (360,0x6f5f647ac907582a013009003881840b205101c00c0052005), (361,0x6c8c4ca12807583041720a801800a4010005), (362,0x1b23d3703ac1820b905402400c205901800a4010005), (363,0x1bd7d91eb2753a10007583241820b9054028013e09804801840b2051018007c010005), (364,0xdebec8f59210007583041720b1054026012006102c8144052005), (365,0x1b23d3709381d60c105c82a012006102c80a4010005), (366,0xdebec8f59224e07583041720a804c02400e206102c8144052005), (367,0x1bd7d91eb273ce24e0e704001e20eb06803241820b905802a013009004382000c205901800a4040005), (368,0xdebea7449c1cc07581840a20310148044010005), (369,0x37afb23d64e79c49c10007583241820b9054026012006102c8144052005), (370,0x1bd7d91eb2449c10007583241820b9054026012006102c8144052005), (371,0xdebec8f59224e08003ac1820b9054026012006102c8144052005), (372,0x6f5f757ac9cf384001d60c904f826012008703881840b205101880a403e005), (373,0x7381d60d0067832413e087), (374,0x1bd7d91eb273ce10007583241820b9054026012006102c8144052005), (375,0xdebeb273700eb06082e413e09804801840b8059014808003e005), (376,0x6f5f647ac908003ac1820b9054026012006102c8144052005), (377,0x37afb23d6484001d60c105c82a013009003081640a2005), (378,0x6f5f647ac912703ac1820b1054026012206102c8144052005), (379,0xd91ea742000f107583241600a004902440c2051), (380,0xdebec8f593a6f14809382000eb064830415006102c8144052005), (381,0x6f5f647ac914809382000eb064830415006102c8144052005), (382,0xdebec8f5939e707582a013009103881840b205101c00c0052005), (383,0x6f5f647ac907583041720b1054026012206102c8144052005), (384,0xd91ea742000eb06482c014009f04902440c2051), (385,0x37afb23d648a402000eb064830415006102c8144052005), (386,0x1bd7d91eb24520100075830415006102c8144052005), (387,0xdebec8f59229008003ac1820a803081640a2005), (388,0x7c02000f907883ac1a00c9), (389,0x6f5f647ac914804001d60c105401840b2051), (390,0x32ec10007883ac1b00d006783341920b8050026411c04c), (391,0xd91e5d822010007583601a00cf06683241820b804c81c00980290100044018008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 328 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x22f116088843f21d10e084e425212104882040f1e60f0c6e434c1a50d1c66a3221900c185842bf15f0acc50627c13c09a83de1ee0f3074c3921bd0db86c433217009204281f80d7064031818609404981f00f4075032017c09804501a80a4050027013004c024003 else (if page<2 then 0x4e2a70d37c9ba4db26cd3629a54aba53d29c93c49123d51e48c9460a2f516e89243fa1f90e286342f21710a883d41c20dd06c82c415a05cfa67d03e79f34f127693b11d78e587213699a9cd0c67d3319984c6a63431998acc52626312188cabc51325b1258928492 else 0x6f0b729b7ada36c9b645aead706b4b59dabad5c69a3491a3ed1e6883435a0cd03680b3e19eecf16743311980cbf65f32bd934c8e62eb08d844c1e60caff57e4bef5f42b0d57eabc555aa8d53ea5f52ca94d480a3e51c28b945aa2c50928393ba9dc4ea27413969c7)) else (if page<4 then 0x8fac7ca3e31f08f7c7863b31958b545a62a71508a144d621510187d43c61d50e785f42be123090843c2020db06a833c0fe06f03480ebf71f9cfbd7d0be49f08f7e7ba3d99ec8f6379d3c59ddaeb6759ba9dd4cea1741b9d5ce2e6372938b5c46e1970bb841c0ede7 else (if page<5 then 0xa55529e8d545da1ad0d285d428a13d09684341aa0c505a7db3dc9ed4f4279f3c09dfcefa77b3bc9ddce4271f38d9c64e2e70d3859bdcdba6d936b9b44d4268733999bccca6613289934c9663b31b98d4c6660d2ff935495e48923d918486e42f20a8fe47e63ef1f6 else 0xa5cd2e296f4b6a5952c695f4ae))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 60, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5182 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 316) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5182 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5182) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.u13Bank13431) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg316 : ∀ k : Fin 2, 5182 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 5241 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (316+k.val)-5182) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 318) : 5182 ≤ seedRef (i) ∧ seedRef (i) < 5241 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5182) := by
  have h := origin1Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5182 ≤ i) (hi : i < 5241) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh1) (i-5182) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5182+(i-5182)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt1 (i-5182) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg318 : ∀ k : Fin 10, 5241 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 5306 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (318+k.val)-5241) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 328) : 5241 ≤ seedRef (i) ∧ seedRef (i) < 5306 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-5241) := by
  have h := origin2Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5241 ≤ i) (hi : i < 5306) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-5241) := by
  simpa only [show 5241+(i-5241)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-5241) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5306, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs316 : i < 316
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs318 : i < 318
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 64 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<64) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<64) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State3]
  by_cases h : i<5306
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5306 < 64 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5306) hj
    change Sat f (wantedMask (i-5306))
    rw [q]
    exact outGood f good _ hj
