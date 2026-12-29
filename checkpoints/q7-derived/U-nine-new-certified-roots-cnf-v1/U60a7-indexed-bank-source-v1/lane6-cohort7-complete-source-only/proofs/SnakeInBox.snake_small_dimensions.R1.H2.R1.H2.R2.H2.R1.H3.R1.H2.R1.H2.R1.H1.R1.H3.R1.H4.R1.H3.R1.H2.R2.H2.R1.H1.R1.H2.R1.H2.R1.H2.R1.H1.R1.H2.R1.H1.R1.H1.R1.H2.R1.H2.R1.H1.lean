import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6e480ca004, 0xe005, 0x85408802400a0030010005, 0x12408440ca05500a0030010005, 0x6c02200ec06002d0120050010005, 0x38819408803b0168050010005, 0x150079034015408803501680a4010005, 0x64012005, 0x2a005401a00880290130050018005, 0xb401a005, 0x41204401680a4028005, 0x2a80d402a005, 0xa401e40ca04f02480a4032005, 0x5200f20680268124032005, 0x5200f20710328124032005, 0x5200f206802a8124042005, 0x3280b404a005, 0x124019404a005, 0x4b00ca04d01d80b4052005, 0x25806c01d80b4052005, 0x2500e905c80b4052005, 0x96025006803280dc052005, 0x25807103280ec05a005, 0x32812408a005, 0x32815408a005, 0x2900710328160092005, 0x5200f20680328184092005, 0xd850330098005, 0x116831814c096047022010e006, 0x118831814c096047022010e006, 0x290068030815c0aa0490110048014008, 0x8640d805002780f006002d0120080018008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0xa803c81a00c204101f00a4048008, 0x9402a00f206502080a4048008, 0x9402a00f206801a80b4052008, 0x69033ce12805b02d015c06801c00b4052008, 0x19ba0a401a00b005702a8140092008, 0x290110048014009, 0x42009, 0x331c14807501a00c205502480ec02400a, 0x7600b, 0x9601b007803001680a804800c, 0x4b015803c01680a804800c, 0x76013, 0xd4d04d016807401e00c8048014, 0x3a81640aa015, 0x12a015, 0xcf40260076018, 0x8003841b80d806802e014009904a02200c0018, 0xe483a01b00d006482e01600a004c822010e018, 0x45a0d806802c014009904a023010e018, 0x22311086601700b504c823c10e018, 0x22311086601b00b804e026410e018, 0x6601aa0b804f826410e018, 0x11883601700b5050026410e018, 0x8b41aa0c905c026410e018, 0x8b41c20d505c026410e018, 0xcc02e014009904b0250110018, 0xcc03601700a004c8250110018, 0xcc03841b00b804c8250110018, 0xcc03541700a004c8258110018, 0x39c1b00d0064831816a0a90500264128018, 0x492018, 0x2800790388104076019, 0x33d00a805100a003c01c, 0x19ba04f027003c01c, 0x7601d, 0x7601f, 0x50018004101f00f0070020, 0x353414006001e4076020, 0xdeb03000c2021, 0x76023, 0x9a02d00f206501d80e006a024, 0x8240e806c0340194088024, 0x8340e806c0340194088024, 0x8600e806c0340194088024, 0x14e027, 0xd4d02a010e028, 0x5c02a410e028, 0xe405c02a410e028, 0x4b2028, 0xc405a029, 0xbc01e40e806802c015c06e029, 0x500180079030810407c029, 0x348194092029, 0x5c015207903881b00c2029, 0x3881a40ca029, 0x3c81a40ca029, 0x960152029, 0x7602b, 0xd0a679c15802c, 0x500180079030810406a02d, 0x6a682800c005a020007002d, 0xa603300ca05c028013408802d, 0x36819409a02d, 0x3881b40ca02d, 0x7682f415a02d, 0x97015a02d, 0x82031, 0x76033, 0x69034262480e004001c00c105c0280080034, 0x12e87d03680f807883b41a80bc05c02d4128034, 0x1b405c02d41640ad0520274132034, 0xd20684c168034, 0x4ca034, 0x4d016806903280ec070035, 0x3a81940aa035, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0x2800c00400104076038, 0x172039, 0x7a03b, 0x7e03b, 0x2800c103c818408203b, 0x1bd6d4d01980c803b, 0x1bd607801c00cc03b, 0xd603b, 0x3440e203b, 0xe603b, 0xdeb03e00f003b, 0xfa03b, 0xfe03b, 0x6f5810c03b, 0xcf4030414203b, 0x690337413406082e415203b, 0x7c836419203b, 0x6f581d603b, 0x8083e41e203b, 0xdeb03f81f803b, 0x331e03b, 0x33cc03b, 0x361603b, 0x6f5b72603b, 0x88c2000ff07883a01a00c105c02800e0040, 0x7001fe0c105e02e0140040, 0x6a6838010005e02e0140040, 0x6a68180040, 0x4081e40e2041, 0x974182041, 0x6a68190048, 0x1840a2049, 0x3c81a40ca049, 0x1ac8070834409c04c, 0x9904b024807883b01ce0d8064821c0e004c, 0xa804c8258124023c10e04c, 0x6b1819c04e, 0x5c01e008003881b00d0050, 0x1c40c2051, 0x1a2051, 0x6c281a8054, 0x3c81d40ca055, 0x1aa055, 0x6c281ac056, 0x1b2059, 0x1ba05d, 0x60010207e03e01e00e0060, 0x8b03c00f207883a81d00e106c02800e0060, 0x22d08003841b80d80680248114060, 0xf003fc1c20dc06c0340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x6e481c0060, 0x1bd607c02040e2061, 0x6b182900e7063821c0d0065, 0x1b40d2065, 0x1d40da065, 0x1b92db207201d40d8064821c0e0065, 0x1ca065, 0x1b6407503980d4066, 0x372407903901c40d4069, 0x1d2069, 0x1b9205881c80e006a, 0x36c80ea074832415206a, 0x36c80f107503a415206a, 0x1da06d, 0x2000f1074038419a0ad0500238110070, 0x4001e20e8073834016a0ad0548298132070, 0x2210f804001e20e8073834015a070, 0xf804001e20ec073838415a070, 0x12c07c02000f10738334160070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x542070, 0xdc96d941e4072, 0x1bd607c01f80f8078, 0x1f2079, 0x6bd40fc07c, 0x202081, 0x11183841a00b00470230110087, 0x264112087, 0x970112087, 0x25c11e087, 0x27c11e087, 0x2bc11e087, 0x4f826412e087, 0xf8834019a0b0050026412e087, 0x5b826412e087, 0x6b826412e087, 0x43a0c6053027c132087, 0x7b03c41d00e706782dc132087, 0x43a0ff070837c138087, 0x7382a414e087, 0x8881d00e706a8340192087, 0x7201f20e706c0340192087, 0x3900f10738360192087, 0x8701a00b00500238118088, 0x8b41a00b00500238118088, 0x11483c419a0b0056828011c088, 0x7201d00d8068032418c088, 0x353408b, 0x8841b80bc050027412808c, 0x22306602b013808d, 0x2b413a08d, 0x33415a08d, 0x3534093, 0x6c826412e095, 0x5a8274132095, 0x6a82d4132095, 0x6a01d00b505682a414c099, 0x5c82d4152099, 0x5c82dc152099, 0x6082e4152099, 0x7c82e4152099, 0x5c82dc16a099, 0x6082e416a099, 0x7c82e416a099, 0xfc04001fa0f9074036016a099, 0x7c82e416e099, 0x7c8304172099, 0x7c8364172099, 0x6c8354192099, 0x7083641aa099, 0x7083641ae099, 0x7c83641ae099, 0x7c83841b2099, 0x7083741aa09d, 0x6f5b47e0a3, 0x5a82b41520a5, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x8c01fa0f1070835416a0ad, 0x1820b1, 0x6c816c0b3, 0x4ca0b4, 0x7c83dc1ce0b7, 0xfc04001fe0f9074039c1b00b8, 0x3f41da0bd, 0x8083f41c20c1, 0x3c41a20c9, 0x7883a41ce0c9, 0x3c41a20cd, 0x7083741aa0cd, 0x7883bc1ce0cf, 0x3c41c20d1, 0x7e83841ba0d5, 0x23008083c41ce0e1, 0x45810107903c41d40e1, 0x7c83c41d20e7, 0x11083f81f80e7, 0x6f5b47e0f3, 0x410129, 0x41a129, 0x422129, 0x428129, 0x432129, 0x41212d, 0x41812d, 0x42212d, 0x42812d, 0x43212d, 0x41a135, 0x420135, 0x410141, 0x418141, 0x420141, 0x410149, 0x41a149, 0x422149, 0x42a149, 0x430149, 0x41214d, 0x430171, 0x430179, 0x418181, 0x438199, 0x440199, 0x444199, 0x45a199, 0x4401a9, 0x4441a9, 0x4581a9, 0x4421b3, 0x4421b5, 0x4581b5, 0x4401c1, 0x4461c1, 0x4501c1, 0x4581c1, 0x4401c9, 0x4601c9, 0x4461e1, 0x4601e1, 0x4461f1, 0x4581f1, 0x4601f1, 0x4581f5, 0x4601f5, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x9944ba259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0x1bd608083c418203b, 0x14006000ec052019, 0x12c07002000c105c02dc15a03b, 0x28413203b, 0x1bd612c07001f20c105c02dc15a03b, 0xce03b, 0x10a81940aa02400c8030010005, 0xdeb036415803b, 0xdeb03e4076028, 0x1bd607c835415803b, 0x25c10c04a015007903400ec05a029, 0x37ac0d505600ec052018]
def ts : List Step := [⟨0x37ac0d50560124076029,60,0x26602e00500100028802c007f8091012801d8052001b0018003800d000d028602f406a00d9015602e803c8107027c04f004080770230052c0a700590176053403e007b0212043808880f2028a053c08a010d0058004002d80720012000004380750292017009f8140028205080430085⟩, ⟨0x4421e007383841b80d80680304140060,4,0x1f6041805100a1⟩, ⟨0x1bd611188841aa0d006082b00c003b,35,0x2fc06180d6008603b807f815101480110022813b015602e80438079020e04f809e00850292020403b80c101e401f40a580f500fc04f409f8140028205080430130⟩, ⟨0xb802a40f2071032818405a029,2,0x2b8061⟩, ⟨0x37ac0d506802b0076029,67,0x3e8083008a016e02200a2007602a601d00a9012e026404ac06980cd018204740a580a600fa02ac08c007e027a01fc0a2814f0228043409d8112015e02380a8008100ee053802c80bb029a01f003d8109021c0444016001000b601c8004800000ea052402e013f028005040a1008601e402e80438079020e04f809e0085⟩, ⟨0x1bd606a82b0076029,10,0x3b00fc00f005500470150028205080430149⟩, ⟨0xdeb035415803b,44,0x116010403f80b90080014009c8138008401480aa80bb029a01ec022004500f804f409d80ef027c04f003e80f20224043808a010d0058004002d80720012000004380750292017009f8140028205080430085⟩, ⟨0x8540ca0550120064018005,2,0xa50007⟩, ⟨0xdeb02b00e203b,59,0x64047002f007e0134053006100b001e003e80ab017401e4083813e010201dc0888118021c052c0a38031027a03c40180069001600080138052027001000ab80f2009200a801681100058004002d80720030002402e013f01300558000008700ea05240a001410284021809e0085⟩, ⟨0x6f5815803b,65,0x9f014800a402b00b0011c01d80548158026204bc091803800780378034800b0060000801380f100a4051c09c00310080055c00c009802ac052c08c0110021c00b0004801001820170079002d005401dc039005b0092021009e813f028001f4040800000ea05040a10086029202e80438079020e04f809e0085⟩, ⟨0xf1074039c1c20d805a82b41520a004c821c0e0018,6,0x818038016603780660101⟩, ⟨0x6f584900b402a80ec018008,19,0x44c0170003001601b0034807200ca04f00428140002200000438075028205080430149⟩, ⟨0x4462210cc03601700b5050026410e018,4,0x1b600d801e00c0⟩, ⟨0x6f5845a0d9053025411c04401d80b4052018,38,0x5300a7022e0070002000a01b400c000080ab017401e4083813e02780214040807700220100000008700ea05240600031027a04fc0a001410284021803e8027009200a80168053⟩, ⟨0x1bd607882d415204401d80b4052018,49,0x6801ec010c06380c5007605740ae0035024604a00938125024c049003680dd0274037807800b0019801680220045027602ac05d008700f2041c09f013c010a05240408077028e0300018813d027e05000a08142010c01f40318159⟩, ⟨0x6f5845a0b804a01c00b005501d80b4052018,45,0x10d022e004801300560036023807f00fc012e034406b80430136031406400c20076048c02200450276000003a8159028e0300018813d027e05000a08142010c01f40138049005400b4057008700ee01e403b0149⟩, ⟨0x6f584b01f003801a00b005701d80dc05a029,31,0x20803d00b600a8006c054001200260478086810c0210005400000750282050804300ab0174041c09f013c010a0204057008700ee01e403b0149⟩, ⟨0x1bd606c81a4076029,10,0x40008e00f4015802c8075028205080430149⟩, ⟨0x1bd611608841f20d905c01c00ae05501d80b4052018,62,0xf811b00c0025000f001b012e032802400a4016c02d004700f8029003b40410105010001c803e80ab0174041c09f013c010a02040ac8031027a04fc0088053015c01dc03c812d00de05800b08133013803c40af007602b6009c024802a005a002402000180000021c03a8149028005040a10086⟩, ⟨0xfa06d01f00f107683501700b5056825006802d,3,0x19c0310063⟩, ⟨0x1bd611604001d80b805b82a00f207003400ec052024,29,0x220148022c05a814600e605040a10086015602e80438079020e04f809e0085010201dc0ac8027009200a80168076029203c40968133⟩, ⟨0x6f581b20b804a01c00ae05501d80b4052018,57,0x220148022c082014402c8058c00300bb02c4048401d80c700de058003d807c00e6041c09f013c010a02040ac8011028e0300018813d027e050003e809a01e2057803b015b004e0124015002d0012010000c0000010e01d40a08142010c05240b08129026604d40af809c⟩, ⟨0x37ac0d905c02500e005501d80b4052018,43,0x1980a2008b0044001805200bb01d603b004d8165025a057c03d807c00e604f00428011028e00c409e813f0280057803b015b004e0124015002d0012010000c0000010e01d40a08142010c052404e0161⟩, ⟨0x37ac0b504a81c00d004401d80b4052018,55,0x34007f00d80192006c05300c3009c018008b80430010001000500db00600110022813b015602e8083813e027802140408159002201000a380c0006204f409f814000fa00240000075028205080430027009200a80168053017202b8043807700f2057803b0149⟩, ⟨0xdeb03640e005501d80b4052018,47,0x26c0758054014804780110099021801b804580bb0042038807180e800e205980b38161013801ec03e007302780214018813d027e0500008815e00ec056c0138049005400b40048040003000000438075028205080430149⟩, ⟨0x1bd605c81c00d005501d80b4052018,60,0x11c003c04900460162004803501160234012c08680060132042808581080176022c01080e401c601c403d807c00e401cc03e80ab017401e4083813e027802140408077006204f409f8140002203c40af007602b6009c024802a005a002402000180000021c03a8141028402180a48168⟩, ⟨0x8c01e20ec073838415a070,3,0x2d40818134⟩, ⟨0x1bd603c81c00d005501d80b4052018,56,0xcc05100458022014805a80b18006017801cc05580ba00f2041c09f013c010a020403b8159002202680af0076026c00e009401210256048801e0169028e059c0ad8027009200a8016800900800060000008700ea05240b400c0006204f409f814002820508043007d⟩, ⟨0xdeb01c00d005501d80b4052018,41,0x8301f20394041010500f405ac09b803802d201f405580ba00f2041c09f013c010a020403b8147006204f409f814002b6009c024802a005a0024000008700ea05040a10086008001d80a48168⟩, ⟨0x6f580e005501d80b4052018,43,0xcc07e00cf01c8023803d005600b202b40b6016800ec02b805580ba00f2041c09f013c010a020403b8147018000c409e813f028001f40ad8027009200a801680090000021c03a8141028402180a48040⟩, ⟨0x37ac05501d80b4052018,50,0x978038019c020004700e4003201e8017809900980460087000500c2005802c007802da056c013802d0054012403e80ab017401e4083813e027802140408077002201000a38031027a04fc0a00009003000000438075028205080430149⟩, ⟨0x1bd602a80ec05a018,38,0x8a8047022400a0025015b00d203780700071017601400a6004202dc01ec022004500f803bc09f013c010a01f4018813d027e05000088040001200000438075028205080430149⟩, ⟨0xdeb02e416807901d80b4050018,68,0x18c00740530093003602d40b50101014e018005880a4005602f802e806400bc022c07000cc00840148022004500e4016c0778001015602e8083813e010205640a380c0006204f409f807d001203dc08c8115022402e4057007700f201d800b010f02260128034814002780214008804000e200000438075028205080430149⟩, ⟨0x6f581720b403c80ec05a018,50,0x5900a4018802f802a802500bc022c06f80e00036009000a001200b2009c0b80076002c0454085010f0224044c025002d005401cc024815900220100000008700ea05240a380c0006204f409f807d00e201a40a001410284021809e0085⟩, ⟨0x20d05a02a00ca03b01c00dc052024,15,0x1ac0100112021201a40a001410284021809e0085004e0124015002d⟩, ⟨0x37ac1800a0030016807803800ec07002d,12,0x13c0120023005e00f601f00390073011605040a10086⟩, ⟨0x37ac0b905a00ec05a018,29,0x11502e6005808f810e02e401b807300e701c2053003d017102780214018813d027e050000880400000021c03a8141028402180a48071⟩, ⟨0x1bd605c80ec05a018,66,0x1a013301b002d408080be003602c403b00ae00e00048009801601d4045808680a402140420011002300b2009c05d808b009e039007180de01b805d0038807b005a00a803e0073009201f405580ba00f2041c09f013c010a020403b815900220100000008700ea05240a38031027a04fc0a00141028402600b78086⟩, ⟨0x1bd60a0030016a07901d80e005a018,37,0xcb0106028c07700f4026200c80900038020200f407500760148023005f004800e0011c0a4808702b2051c060007d02ea037004c016f006204f409f8140011605040a10086⟩, ⟨0xf1076039c1c20d505c02d415a0a004c821c0e0018,3,0xe00b500ea⟩, ⟨0xdeb030016a07901d80e005a018,56,0x6603f405480e9011c0068052017701fc006c0538060016201d8057002b002c043c08c0116022a05d8032008b00e4016c05580ba00f2041c09f013c010a020403b8159002201000a380c0006204f409f814000fa0024000008700ea05040a10149013005bc0430175⟩, ⟨0x1bd6078830417809403c80ec05a018,50,0x2f811c013a006c08b80d501ae0348047801a0120005c02180c20148023801b803e007400e4091812d025804a804501440088011409d8000010e01d40a48147018000c409e813f028005040a1007d013005bc043017501ea02340318159⟩, ⟨0xdeb05c01f00f003881b00d0061,3,0x2540528096⟩, ⟨0x6f581f00c105a80ec05a018,55,0x418081008902a204c40968121007000e801e80ea014805e808e81110158018400b007800ec05e4079808d000001d405580ba010e01e4083813e027802140a4808100ee051c060007d00c605640ba80dc013005bc018813d027e05000a08142010c02ec03e007b⟩, ⟨0xdeb02e0076028,18,0x2880420088011409e813f028003bc09f013c010a01f40550075028205080430149⟩]
def os : List (Nat × Nat) := [(336,0x37ac0d50560124076029), (337,0x4421e007383841b80d80680304140060), (338,0x1bd611188841aa0d006082b00c003b), (339,0xb802a40f2071032818405a029), (340,0x37ac0d506802b0076029), (341,0x1bd606a82b0076029), (342,0xdeb035415803b), (343,0x8540ca0550120064018005), (344,0xdeb02b00e203b), (345,0x6f5815803b), (346,0xf1074039c1c20d805a82b41520a004c821c0e0018), (347,0x6f584900b402a80ec018008), (348,0x4462210cc03601700b5050026410e018), (349,0x6f5845a0d9053025411c04401d80b4052018), (350,0x1bd607882d415204401d80b4052018), (351,0x6f5845a0b804a01c00b005501d80b4052018), (352,0x6f584b01f003801a00b005701d80dc05a029), (353,0x1bd606c81a4076029), (354,0x1bd611608841f20d905c01c00ae05501d80b4052018), (355,0xfa06d01f00f107683501700b5056825006802d), (356,0x1bd611604001d80b805b82a00f207003400ec052024), (357,0x6f581b20b804a01c00ae05501d80b4052018), (358,0x37ac0d905c02500e005501d80b4052018), (359,0x37ac0b504a81c00d004401d80b4052018), (360,0xdeb03640e005501d80b4052018), (361,0x1bd605c81c00d005501d80b4052018), (362,0x8c01e20ec073838415a070), (363,0x1bd603c81c00d005501d80b4052018), (364,0xdeb01c00d005501d80b4052018), (365,0x6f580e005501d80b4052018), (366,0x37ac05501d80b4052018), (367,0x1bd602a80ec05a018), (368,0xdeb02e416807901d80b4050018), (369,0x6f581720b403c80ec05a018), (370,0x20d05a02a00ca03b01c00dc052024), (371,0x37ac1800a0030016807803800ec07002d), (372,0x37ac0b905a00ec05a018), (373,0x1bd605c80ec05a018), (374,0x1bd60a0030016a07901d80e005a018), (375,0xf1076039c1c20d505c02d415a0a004c821c0e0018), (376,0xdeb030016a07901d80e005a018), (377,0x1bd6078830417809403c80ec05a018), (378,0xdeb05c01f00f003881b00d0061), (379,0x6f581f00c105a80ec05a018), (380,0xdeb02e0076028)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 336 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x26012c09544a9253125c92648c243120c8fe47723a918c8a03f31f68e9c7122d816b8ac854a27f13a0988456229110888043c21d0e206882aa154093849024411008683d81c00db06c03581860be058029414009704501ec0de05e02b013c07203601800a8048020 else (if page<2 then 0x5c32e056fcb7a5bcade16e4b715b6ada16c6b525a52d255d0a9953ea9e94dca55523290947ca2550c27993b29c74a4a52126691948723fd1e88dc450a2590de86e436213506c8063e71f2cf487a33d11df8e3471738b1c38dde6b6332993cc365de2d916b0aca4d3 else 0x902c6e634f19d8be4582275125891c3ce1db0e886742f213907d83e41e60f106181ec0e205f02e8134095f84fa87c2be0df04f5279c3cc5e16f0076abb3dd98ebf74cb9e1cb6e276b43575a90d1b67d33c9916c5b61b3071834be55d0ae7973ab9c5cdae5d72cb8f)) else (if page<4 then 0xb67db36d736aeb2dd902c3d609af2d772bab5adad3568aac351fa80522e8cb464a31d1868b9455a2a514289d44da26512288b444a21510687f3be9ddced673334899c4cd263f31d9764b165692b0952ca8a53d27f935c9824ab24e926c93249723f91dc8ea44521d else (if page<5 then 0xcb3e59b2cb964cb1654f2a594cca2e4e7271933c9964c3237918c70e37719d8cdc66632f16b8b2c56625f12b894c43e217109883c39e1bf0b780cc01e00b003800bffdfbafdb7ecbe75f36f797bbbdd5ee6f717afbd75eb6f597abbbfdd3ee8d727b925bfadd56e1 else 0xd696b4359facad62eb0b579a7ad2ce9333db9aacb6e5b32d5968))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 4, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6522 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 324) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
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
theorem origin2Pg324 : ∀ k : Fin 1, 6565 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 6609 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (324+k.val)-6565) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 325) : 6565 ≤ seedRef (i) ∧ seedRef (i) < 6609 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6565) := by
  have h := origin2Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6565 ≤ i) (hi : i < 6609) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6565) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6565+(i-6565)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6565) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg325 : ∀ k : Fin 1, 6609 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 6669 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (325+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 326) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg326 : ∀ k : Fin 2, 6722 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 6777 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (326+k.val)-6722) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 328) : 6722 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-6722) := by
  have h := origin5Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6722 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-6722) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6722+(i-6722)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-6722) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg328 : ∀ k : Fin 1, 6777 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 6826 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (328+k.val)-6777) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 329) : 6777 ≤ seedRef (i) ∧ seedRef (i) < 6826 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-6777) := by
  have h := origin6Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6777 ≤ i) (hi : i < 6826) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-6777) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6777+(i-6777)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-6777) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg329 : ∀ k : Fin 7, 6826 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 6867 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (329+k.val)-6826) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 336) : 6826 ≤ seedRef (i) ∧ seedRef (i) < 6867 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-6826) := by
  have h := origin7Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6826 ≤ i) (hi : i < 6867) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-6826) := by
  simpa only [show 6826+(i-6826)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-6826) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6867, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs326 : i < 326
  · by_cases hs324 : i < 324
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs325 : i < 325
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
  · by_cases hs328 : i < 328
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs329 : i < 329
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 45 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 45, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<45) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<45) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State8]
  by_cases h : i<6867
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6867 < 45 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6867) hj
    change Sat f (wantedMask (i-6867))
    rw [q]
    exact outGood f good _ hj
