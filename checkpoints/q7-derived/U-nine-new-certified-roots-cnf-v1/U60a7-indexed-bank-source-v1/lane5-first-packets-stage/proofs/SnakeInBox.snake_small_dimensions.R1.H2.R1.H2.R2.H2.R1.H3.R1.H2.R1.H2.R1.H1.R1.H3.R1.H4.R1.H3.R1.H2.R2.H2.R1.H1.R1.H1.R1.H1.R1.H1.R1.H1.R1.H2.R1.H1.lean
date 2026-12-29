import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x1bd7cc7013c09a0300100074010004, 0x1bd7061813c092037013006401c004, 0x37ae05c01e0074032005, 0x6f5c09a04901a8090032005, 0x6f5c0aa04d02080b403a005, 0x6f5c0a002f0100030010007, 0xfe024806401e007, 0x36cd9e80a403a810c06a03401840ae04901d0048014008, 0x8440a00300100038018008, 0x8640a00300100038018008, 0x6f5c0a00300100038018008, 0xdebe6e810c0500208038018008, 0xdeb8a804c825812403300c2050018007c018008, 0x6f5c0c204f0178080018008, 0xe003401840b80570278124040008, 0x9401a00700300148098048008, 0x4c81a80d204a01d00e405c02c01580a904401a007003501800b4052008, 0x69033ce12805b02d015c06801c00b4052008, 0x8c03641920c304c00e8070008, 0x1b660a4030c0d00580268124074008, 0x5200d0058028012408c008, 0x6d9b3d014807502880d00580278134092008, 0x5200ce05802a8134092008, 0xc30248048014009, 0x66e8052009, 0xdebea6b3740fe07e0184074009, 0x1bd7cdd030c0c2009, 0xcdd026010c009, 0x35359e80e403e4186009, 0x1bd705402600f206802c00b4052022010006402400a, 0x361400b, 0x8100b803c010007402800c, 0xa603300d206502e014009a00c, 0xb403a00d, 0x13405a00d, 0x9704420f106e030c05a00d, 0xbc03e00f, 0x4001e20e806181c003e00f, 0x1a9a0a6052819806c02e015409a00f, 0x11e00f, 0x3614013, 0x12a015, 0xdeb84001f20f106a830c1700b005682a413e094047018409203a01680a003a018, 0xcdd026010c018, 0x492018, 0x37ae05e01b80bc03e019, 0x1a9acdd038018009804302040c205802080a4040019, 0x2080e4052019, 0x3c80e4052019, 0x1bd7cdd026010c05802800e0060019, 0x1c80dc06a019, 0x25c1240380072019, 0x19ba12e04601c00980430160080019, 0x37af9ba060826010c08102c0140082019, 0x1a9acdd00e803c01c, 0xcdd021803c01c, 0xcdd663413801c, 0x37ae06102a80d405a01d, 0x2080f405a01d, 0x30817409a01d, 0x1ac60e603f41e20ca06201840ba01d, 0x3535a3f05d027807401e, 0xcdd663413c01e, 0x30817c09e01f, 0xb003800c205e02e01600a0020, 0xb003800fe06102e01600a0020, 0x1a9acdd0184074021, 0xd2066343500e805c02c015a0a204400d0050022, 0x186023, 0x1a80b4052025, 0x14a025, 0x69033ce0ff06082fc052027, 0x14e027, 0x2000e806082d415a0a90500220080028, 0x8003c41920c305c02a40e0028, 0x19e8054028810c028, 0x6a01d00b80548290110028, 0x6a01d00b80548298110028, 0x4b2028, 0xdebe6e813008602c00d4060029, 0x1c80dc06a029, 0x2080e406a029, 0x36cc0c30348124074029, 0x1b66cf466e82900ea04301a80c2058027812408e029, 0xd0a679c15802c, 0x4ba02c, 0x97006202d, 0xa603300ca05c028013408802d, 0x7682f415a02d, 0xd0a679c15c02e, 0xa804c8258124033819802e, 0x6202f, 0x7782bc14e02f, 0x82031, 0xcf4030c150031, 0x69034262480e004001c00c105c0280080034, 0xd20684c168034, 0x4ca034, 0x12e0104072035, 0xd4d690016c036, 0x4a01860a803801a0074038, 0x6a684901c008003f41c00c105c028008003a, 0x24811087002000ef06182e008003a, 0x36cc0c303c81a409203a, 0x38216007f03f41f00f106c0354186099030816009a03a, 0x8003c41d00c305781c009c03a, 0xd85033809c03a, 0x6181c00c003a, 0xdb367a01d408603501980c803a, 0x1fc0fc07903a817407e03e01c80d403a, 0x40a07e03e01c80d403a, 0xdb3830c0e003a, 0x11906181f80f803a, 0xd4d66ec17403a, 0xd4d690417403a, 0x38418603a, 0xd4d030010c040, 0xa803800fd07c83c41b00d006082a4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x1c907f03f01e40ea06082e0140040, 0x26412e09201c0040, 0x4081f40c2041, 0x4081fc0c2041, 0xf006182040c2041, 0x1b9307c02040c2041, 0x6f5b7260e60720380102041, 0x2a8134092045, 0x6a68190048, 0x1840a2049, 0x192049, 0xa804c825812402b809c04c, 0x1ac8078834409c04c, 0x12c04001e20e806182b40e004c, 0x11083b01c80cd065032011204c, 0x1ac60e603f419e0ca062027411804c, 0x358c1cc078830c15a04c, 0x6b183980fd078837018604c, 0x6b1819804c, 0x1840a204d, 0x3081740aa04d, 0x7c02000f1074033416004d, 0x7381a00cf06182fc13e04e, 0x7381ae0d0067830c13e04e, 0x7381e20de067830c13e04e, 0x358c1ce078830c15e04e, 0x6b1839c0ff078837818604e, 0x6b1819c04e, 0xa403e41b20c806182640d0050, 0x5201f20d906182640d0050, 0x6c281a8054, 0x6c281ac056, 0x66e839c0f106181840be057, 0x510218100058, 0x2040fa05d, 0x1ba05d, 0x1be05f, 0x37260fe07e02040f2061, 0x1bd6dc983e0102061, 0xff06182e015e061, 0x1d2069, 0x18606b, 0x1da06d, 0x4001e20ec064830c152070, 0x4001e20ee064830c152070, 0x4001fa0f907883a01b00d506802e015a070, 0x12c07c02000f10740334160070, 0xfd07c83c41d00d806682e016a070, 0x7c83c41d00d8064830c170070, 0x2000f907a03c41d80e806c0340170070, 0x7c02000ff07883a019e070, 0x7c02000f107603a01a0070, 0x7c02000f107703b01d0070, 0x542070, 0x6d98186073, 0x1b9307c01f80f8078, 0x36ca0fe07e03e01e4078, 0xde06e4c1f0078, 0x1f2079, 0xdeb6e4c0fc07c, 0x1fa07d, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0x202081, 0x353422107f03f0174086, 0xdc967a01d4086, 0x186087, 0x1a2089, 0x9703980f106e033418608c, 0x2f413a08d, 0x33413a08d, 0x492098, 0x1f808003fc1f20f106b82e0152099, 0x3900f106c0324186099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0xcdd663413c09c, 0x6082f415a09d, 0x6082f416a09d, 0x7e830417a09d, 0x37417a09d, 0x37c0fe05f82d815c09e, 0x6082fc15e09f, 0x7f830417e09f, 0x7581b00d7069031817e09f, 0x37c17e09f, 0x30c1820a1, 0x1860a3, 0x5b82bc1520a7, 0x4b20a8, 0x3c41620a9, 0x1c807883241860a9, 0x7c83c41d20a9, 0x4ba0ac, 0x3c41620ad, 0x6082f416a0ad, 0x7e830417a0ad, 0x7e83c41da0ad, 0x3dc0fe07783981a20ae, 0x1820b1, 0x4ca0b4, 0x7e830417a0b5, 0x19bacc6892438010007e83041700b7, 0x7f830417e0b7, 0x7c83dc1ae0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x43a0fe07e03c81d40ba, 0x4420fe07e03c81d40ba, 0x4500fe07e03c81d40ba, 0x4600fe07e03c81d40ba, 0x1860bb, 0x3fc1be0bf, 0x3fc1de0bf, 0x18a0c3, 0x18e0c3, 0x54025c0e403c41920c3, 0x1960c3, 0x6b183980f1076037019a0c3, 0x1a60c3, 0x8741fc0f806f03601ae0c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x35ea0c3, 0x36160c3, 0x36c80c3, 0x3900e806c032418c0c4, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83c41d20c9, 0x3c41a20cd, 0xa803e010007e83c41d00cd, 0x7e83c41da0cd, 0x3c41a20cf, 0x7f837c1ae0cf, 0x7e83e41ea0d5, 0x3f41ea0dd, 0xdeb6e4c1fc0fc, 0x420119, 0x37ae119, 0x428129, 0x432129, 0x37ae129, 0x422149, 0x42a149, 0x430149, 0x37ae149, 0x42214b, 0x42214d, 0x37ae14d, 0x420161, 0x37ae161, 0x4421a5, 0x4521a9, 0x4621a9, 0x4621bf, 0x4381c1, 0x4401c1, 0x4501c1, 0x4621c1, 0x4401c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4521cf, 0x4401d7, 0x4401ef, 0x4521ef, 0x4401f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4401f9, 0x4501f9, 0x4601f9, 0xa804b8258, 0x353598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0xc305c01c00b203a, 0x1fe0f8078830c17007803081600a003a, 0xdeb87041e20c3038016007402c, 0x38010007f83c41860b805681e008003a, 0x1fe0d806182e00e003a, 0x37ae22808003f41b00c305c018408003a, 0x37ae1cc0e004001fa0c305c018408003a, 0x1e00d806182e00e003a, 0x8843980fd07c83601860b805681fc0e003a, 0x8a41fa0f906c030c1700ad03f01c009a03a]
def ts : List Step := [⟨0x1f80a605201fa0f906c03441860b80380134074008,38,0x3680210046005c0468056012e04d4083804f01c8014c0508016010201ac07f0105020403d80510138027401cc09d813c01f603a805700700172026809f00bc01a40514046006c⟩, ⟨0x7301fa0f906c030c1700ad03f01c009203a,47,0x1b402c0056002e020004680f1026a025c084004f014c02a802980a10028028805700700172026809f00d201b802300a40133028e006c039006c022a044805b0142017604e009d0073027603a805e00f60112051409e00fb⟩, ⟨0x3e41e20d8064830c170070,2,0x548101⟩, ⟨0x1cc07e83e41b00c305c02b40e003a,20,0xee036c068811d00ea051803e01490102052809d813c01f601b005c809a027c02f00690145⟩, ⟨0x1cc07e83601860b805681c009203a,64,0xd2030404b805b01be023402e804e0094010806e8105017a02c0026004f015a0238056006800a6028400a00f500e802b80218070028402d406c80dc011802240a28112022e006c0390144023204b40978143013e02e4068807500fc052c03600bb027004e803980ea01ec026809f00d2017804ec09e00fb⟩, ⟨0xe603f41b00c305c02b40e003a,61,0xd006e03c401e809c008402c0031001e00a000b006080a100be013006a00c301fa0290040814c0046050009081440286006c08b807e013e052c046008901da03b807800450052007c05d8138027401cc07b0074015c010c036007201d404ec09e00fb0172026809f00bc01a402d406e0145⟩, ⟨0x22807e83e01b00c305c02040c203a,14,0xa1807e013e02ec09c013a00e604ec09e00fb01d402f007b00b9⟩, ⟨0x7002000fd06182e015a040,8,0xee036c0688075017804ec09e00fb⟩, ⟨0x1f00e703f41f20f106181c00b004c0248104074008,40,0x1080188016809200a400c002a004c01a8019400a80d70142040c04580a200e402b803800b9010401b0087011200fe03d004d00d201ea02ec09c013a00e604ec09e00fb01d402f007b0074⟩, ⟨0x3f41b00c305c02b40e003a,45,0xa1015800500a40150022a044803f814f010200740a5014e024004c0099811f025004900930125024e048c0a680dc01e803d405d8138027401cc09d813c01f603a807b007400d801c005c809a027c02f00690145⟩, ⟨0x3f41b00c305c01c008203a,56,0xc6004408d00870230018406f8131025c02a008201030116005002980810224043806b814a00fe01f807a00f001ea04dc05d813801ec01d003600700172026809f00bc01a4015c02a80f9027401cc00c804f00e403a809d813c01f6035406a013501b005440570145⟩, ⟨0xa802000fd07c83c41b00cd06082a4140040,6,0x8f813100ec040c08100d7⟩, ⟨0x3f41f20d806182e00e003a,53,0x3c007001080130116016c002808781120222008c00a008b02a6014c041008101ae052805d813801ec01d0021806c00e002e404d013e01a405080a2805700aa03e409d007301a80064027813501b00544057007201d4034403a8152017804ec09e00fb⟩, ⟨0x1fa0d806182e00e003a,52,0x82027404e00f30114026000a000800a6020808e0081028803bc0928121022e04480a7009f02a8054800c804f026a03600a880a20052007c05d8138027401cc07b0074015c010c036007201d404ec09e00fb00e002e404d013e017803480a10145⟩, ⟨0x9641b00c305f82e00e003a,54,0x660092019e038c02a009801ca005400400d700a6035002780ee01e40288014801f00e002e400d0072023603a4094812b026402e80890109010402040a500b1013c026809f00d2017604e009d007301d402f007b014201ee055407e0145027604f007d806c⟩, ⟨0x1b00c305c01c008003a,57,0xdd015a02b006680a1018e0050064008900b2036002b013502ac01e003b80d100ea03d407c00ae00e002e400d0072023e03a4096012e0174048c0730112021202040a500b1013c01b004d013e01a402ec09c013a00e603a805e00f6028403dc0aa80fc028a04ec09e00fb⟩, ⟨0xd806182e00e003a,17,0x6e00f601f00ab8155028403d807b80a201d401b00578070013404f805e00d2⟩, ⟨0x37ae10007c83c41860b8056827c128061026812408203a01680a003a005,23,0x25c01580050006035402600d2027004e803980280018008c041001b00e403a809d813c01f602f001e003b⟩, ⟨0x30c170070034812408203a,58,0x2d006a000c000400001590054008001d803c007e00e0013000c0046021806c0056026a013c02980a101f203e009b00ae008602e402f007e00fa01bc03e007b014402bc038001b00fe03d004d013e01a403d405d8138027401cc05e00f600e801c8075013b027803ec041006c⟩, ⟨0x1860b8038012408203a,44,0x10c035c06c004c009e00d00178036006400b00608014012a05680410083008601c005c815800bc01f803e8112003601fc07a009a027c034807a80bb027004e803980bc01ec01d003900ea027604f007d806c⟩, ⟨0xc305c01c008203a,35,0x12c0260030002600b0063008102b6006c038807f00fa01ec03e007e01e803d403900bb027004e8039813b027803ec07500f600e801b005c809a027c02f00690158⟩, ⟨0x12403c41920c305c02a40e003a,12,0x23e019c0910120014a035805c809a027c02f0069015c⟩, ⟨0x25811483c41d00d006182e00e005702a80e8060008,36,0x4e002408a0113022c028c02080ac014e0264097812a00e8010c03900ea01bc01d40ae013b027803ec046002300ac023404300d8026a02b805c809a027c02f0069006c⟩, ⟨0x3e41e20c906182e00e003a,41,0xe800cc050408f015e01b004d402f80d402ba00700608098012e031808000ff020202cc07b00f700e404e009d007301d401d005700b9013404f8069015801a201d40ae00bc027604f007d80fe⟩, ⟨0x7883241860b805402600e003a,61,0xd006e03c401e009c0084037005b80b1027e008c046008902480474059006000c400c402800130058030407b80fc026e03e403a004301720560068807502b8042c08b801b013e057c04d013e017603d8039006c009802f0069005f027004e8039813b027803ec075005601b004d406a00ae⟩, ⟨0x382160078830c15a06102c015c0aa03a,16,0x8202340460099011204a8092011e023a01d0021807201d404ec09e00fb⟩, ⟨0x3c41920c305c02a00e003a,43,0xe8030803901b4032003b81610130025c06280c402c0036002b013501a803e009b80f900e402b805c815801a201d40ae0117013e057c036009a027c034805d8138027401cc09d813c01f603a805e00f6⟩, ⟨0x1e20c906182e00e003a,32,0x1d801e403c0144023e04900910120014a03580b1009f02be03dc05d8138027401cc07500f600d802e404d013e01a4034403a815c017804ec09e00fb⟩, ⟨0xdeb8884380100078830c1700610280100074008,33,0xb0048015406c00250196032002e003e018e016806700a00174051009200f8027204dc07c813a00e6010c03900ea00ee01e00688075017804ec09e00fb⟩, ⟨0x6f5c39c0ff078830c17e0bd05c018408003a,31,0x1e801680df01b000b806480c8008000f8063806400b4024c07580ce01c4028007c0139026e03e4039013a00e603a803a0075017804ec09e00fb⟩, ⟨0xdeb89703800f106182e00e003a,54,0x9280be01d0032c05f80ca018e023c04280940116015000a001500a6013c09a80f601ee03e0051013d01f401c809c013a00e603a80570070022405940948164010400600408163003e00a403c00770172026809f00d201a201d405e013b027803ec0ae006c⟩, ⟨0x6f5c3800f106182e00e003a,42,0x488094001c016806800cd0044031c01c80c801b001580b3012902c803e407c013a00e6010c03900ea0030007c01480820102058c036007700f0034405c809a027c034803a815c017804ec09e00fb⟩, ⟨0x37ac1c008003c41860b805681e008003a,13,0x1090282053c05d8138027401cc09d813c01f603a805e00f6⟩, ⟨0x38010007e83e41b20c305c01a00a004001d00b4052008,30,0x8680120222033404b0033018e018403200c1005a032807000e100cc03e009b80f900e401cc075007400ee01e00688075017804ec09e00fb⟩, ⟨0x3800f106182e00e003a,62,0x88010c012c00400608051008c01e803080df0192031c0320048019c0388084816900a6013c02b813500aa03600b400b3013e059c03c007701f004dc07c8072017604e009d007301d403d803a00ae00e002e404d013e01a40560068807502b802f000c001f005202080408163027604f007d806c⟩, ⟨0xdeb09701fe0f106182e00e003a,53,0x54002a043c08500350058030804c000f013601ac05a00ab0170028803a004300e402e40ae0018003e00a4041012f023c04d008f816a00a6013c038008102c6035c04f806c013404f806900bb027004e8039813b027803ec07500bc01ec035009a80ae⟩, ⟨0x6f581e20c305c02b00e003a,54,0x1e00380084009808b000a021e044400a00230116040c08480b602d6035c04f80bb027003d803a004300e402e404d013e0178034800c001f00520208036012f023c05a802b805501f204e803980ea01a8014c027813501b002b8038008102c604ec09e00fb⟩, ⟨0x1e20c305c02b00e003a,52,0x20c024c05d00880180031c04800850128022c02a009800280054004011202d8014c027813501b002f007680f001ec03e0051013d01f401c809c013a00e603a80570070027c006000f8029010402040b1813b027803ec0360124023a04a808f016a⟩, ⟨0x6f5c1fe0f106182e00e003a,38,0x7006b00b402ac05000f9027401cc021806c00e403a805c809a01780348097811e004605000508014022402240b68124023a05a809f00180102058c09d813c003e00a407d8070⟩, ⟨0x37ae0f106182e00e003a,70,0x3800200000010016806400b6037c02380d300920174035804a0088013402700dd020a02f405600ad01b8039c0b7004c009e023802980a10028044807a80f601ee03e00228072027004e803980ea015c01c005c809a027c034806f00d100ea057005e00180102058c09d801f00520464096812f023c02240b68124023a05a809e00fb⟩]
def os : List (Nat × Nat) := [(328,0x1f80a605201fa0f906c03441860b80380134074008), (329,0x7301fa0f906c030c1700ad03f01c009203a), (330,0x3e41e20d8064830c170070), (331,0x1cc07e83e41b00c305c02b40e003a), (332,0x1cc07e83601860b805681c009203a), (333,0xe603f41b00c305c02b40e003a), (334,0x22807e83e01b00c305c02040c203a), (335,0x7002000fd06182e015a040), (336,0x1f00e703f41f20f106181c00b004c0248104074008), (337,0x3f41b00c305c02b40e003a), (338,0x3f41b00c305c01c008203a), (339,0xa802000fd07c83c41b00cd06082a4140040), (340,0x3f41f20d806182e00e003a), (341,0x1fa0d806182e00e003a), (342,0x9641b00c305f82e00e003a), (343,0x1b00c305c01c008003a), (344,0xd806182e00e003a), (345,0x37ae10007c83c41860b8056827c128061026812408203a01680a003a005), (346,0x30c170070034812408203a), (347,0x1860b8038012408203a), (348,0xc305c01c008203a), (349,0x12403c41920c305c02a40e003a), (350,0x25811483c41d00d006182e00e005702a80e8060008), (351,0x3e41e20c906182e00e003a), (352,0x7883241860b805402600e003a), (353,0x382160078830c15a06102c015c0aa03a), (354,0x3c41920c305c02a00e003a), (355,0x1e20c906182e00e003a), (356,0xdeb8884380100078830c1700610280100074008), (357,0x6f5c39c0ff078830c17e0bd05c018408003a), (358,0xdeb89703800f106182e00e003a), (359,0x6f5c3800f106182e00e003a), (360,0x37ac1c008003c41860b805681e008003a), (361,0x38010007e83e41b20c305c01a00a004001d00b4052008), (362,0x3800f106182e00e003a), (363,0xdeb09701fe0f106182e00e003a), (364,0x6f581e20c305c02b00e003a), (365,0x1e20c305c02b00e003a), (366,0x6f5c1fe0f106182e00e003a), (367,0x37ae0f106182e00e003a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 328 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x3a09ce4e5071b3801bf8de06d73699a48d1c67e3281930c6c63430517f0bd858229893ac8fe46d23291048763f51f88f887b839d1ca0dc06dc3691b20d6c6ac3441928c8063830517f0bcc5dc2d81690a3c51027e13c09dc4ea266112085022c0da0668068028010 else (if page<2 then 0x760ba8dd3ee9b74d3a05ccae62730b94dc5ad5b6acb561aa0d4669d34e5a58d2368f346da32d1568033f5920c7161c30a984cbc05d3ae756f6b5f5aead69614ac954f2a495189dd4dea64531e9804aca4b925691048623d91a28be44921d10808013ed1eecf74761 else 0xad8d696b034ffa41d1de87b438a1bd0da86542ea10d07a8314019f6cf167733af9d24e327133869be4da66c336098ccc2e5e526192cc92a3371918c7c5962b515289bc35a1a9098848c24211308784340ea04701f80a4019fecfd27e6bed5f36f917bf3d19e7aeea)) else (if page<4 then 0xcc0e5fb265931c9864bf25d92dc9664af255929c93e48f243920c8fe46b2338fec7ee3731af8d5c69e34b1798bac51e28713588cc3fe1bb0b7854c25610b07f83ec176062ffd7f8bef5e3eea972eb96dcb2e4b718b87dc3ae17708b795b9edcb6e4b6f5b12d3f5b2 else (if page<5 then 0xe4171fb869c33e18f0bb85bc2ce15f09b821c03e00efff7e3bf0df7efb77d3be7ddf6ebb759babdd56ea7751ba6dd2ee7b739b9adc66e2b711b87dc36d4f6a3b43d7debe3593ac6d606af3577abad5ce9a34cfa66d2ae94b4839edce9e6c335b9a8cd3e67b319983 else 0xe4f7277939c97e4b7257915c83))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 7234 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 7234 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 7234 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 7234 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 62, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 7234 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 318) : 0 ≤ seedRef (i) ∧ seedRef (i) < 7234 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 7234) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2.u60Bank52396) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg318 : ∀ k : Fin 10, 7282 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 7327 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (318+k.val)-7282) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 328) : 7282 ≤ seedRef (i) ∧ seedRef (i) < 7327 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-7282) := by
  have h := origin2Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 7282 ≤ i) (hi : i < 7327) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-7282) := by
  simpa only [show 7282+(i-7282)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-7282) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7327, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs318 : i < 318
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 40 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 40, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State3]
  by_cases h : i<7327
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7327 < 40 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7327) hj
    change Sat f (wantedMask (i-7327))
    rw [q]
    exact outGood f good _ hj
