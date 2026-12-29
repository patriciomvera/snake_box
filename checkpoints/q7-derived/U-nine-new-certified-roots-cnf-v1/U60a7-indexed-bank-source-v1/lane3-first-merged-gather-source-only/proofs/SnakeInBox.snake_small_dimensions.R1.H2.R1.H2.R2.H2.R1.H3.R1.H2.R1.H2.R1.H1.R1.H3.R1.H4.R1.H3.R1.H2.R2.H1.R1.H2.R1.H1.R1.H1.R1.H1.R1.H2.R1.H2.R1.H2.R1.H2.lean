import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x66e800c004, 0x1680a404a005, 0x35e9a9b06a033008a005, 0x6f5c0f2068033815c0aa0380100064010007, 0xa2009, 0x67a014400b, 0x6f5c0b803c010007402800c, 0xa200d, 0x6f5c0bc03e010007c02c00e, 0x4b815c06e01f00bc04c00e, 0xa200f, 0x3374013, 0x37ae07d03080b403a014, 0x12a015, 0x4c80e4032017, 0x12e017, 0xcc02e014009904b0250110018, 0x19bacc686601ae0d505c0264110018, 0x492018, 0x2080e4052019, 0x3c81840b2019, 0x920132019, 0xcdd663413801c, 0x2080f405a01d, 0xcdd663413c01e, 0x6f5c0bc05701b80bc04001f, 0x3f80fc05e01f, 0x3f81840be01f, 0x50018007f02080f0070020, 0xa2021, 0x33d00a80510218050022, 0xcf466ec144022, 0x186023, 0x5480e4052027, 0x4b2028, 0x2080e406a029, 0x3c8104072029, 0x25c03c8180072029, 0x25c08003fc1e20d0066830c1600ad05481c0098029, 0x7482a414a029, 0x7482a414e029, 0x7482e4152029, 0xd603b01600ad055029011802c, 0xd0a679c15802c, 0x4ba02c, 0x500180079030810406a02d, 0x97015a02d, 0x11602f81740af056029811c02e, 0x6b81dc0be05782a814c02e, 0xd0a679c15c02e, 0x3f810407e02f, 0x96415e02f, 0xd20684c168034, 0x4ca034, 0xd20684c16c036, 0x3f81e40ee037, 0xbc01f40f207403401840b0038, 0x2f007903981a00b0038, 0x5e00fe07903a01a00b0038, 0x5e010007903b01a00b0038, 0x172039, 0x68fc1900c005d012008003a, 0x1a4106402e809003a, 0x36ce03b, 0x6f5c10007f03b01b80bc03e, 0x2040fe03f, 0x17e03f, 0x26412e09200c0040, 0x4081f40c2041, 0x4081fc0c2041, 0x4081fc0f2041, 0x14409a049, 0x1840a2049, 0x1c40a2049, 0x1a9b07f03401860ad04e018009c04c, 0x4001fe0f1076033c19a0c305801c009c04c, 0xff078837819e0cd06182b409c04c, 0xa804c825812402b809c04c, 0x4001c20dc06c03341940c405002300c004c, 0x8003c41dc0cd06182b40e004c, 0x3e01cc07e83c41d00cd06503100e004c, 0x4001e20ee07603701b40ce06683100e004c, 0x3b01b80d006683101600a0047023011004c, 0x11083b01c80cd065032011204c, 0xe603b01a00cd065031011804c, 0xe603f41d80e1066832811804c, 0x3980ec066830c11e04c, 0x11083701b40d806a834019a0ca06202e813c04c, 0x3980f1066830c15a04c, 0x7301fa0f1070833418604c, 0x7301d80dc066832818804c, 0xd646a6c3980ec06e032818804c, 0x8b41d80dc067033418804c, 0xd646a6c19804c, 0x14409e04d, 0x1840a204d, 0x1c40a204d, 0x33411a04d, 0x97019a04d, 0x4001dc0e106f03701a00cf06182800c004e, 0x10e83f41c20cf061827011c04e, 0xe703781a00cf065031811c04e, 0xe703b81a00cf065031811c04e, 0xe703fc1a00cf065031811c04e, 0x39c0f1067830c15e04e, 0x7382020ff068033c18604e, 0xe703b81bc0d0067832818c04e, 0xd646a6c19c04e, 0x1840a204f, 0x1c40a204f, 0x97019e04f, 0x7081840ba051, 0x7081840be051, 0x1c40c2051, 0x7082040c2051, 0x1fe0e106181e40e2051, 0x10107f830c0f2051, 0x7f8360186051, 0x1a2051, 0xd7a6b1c1a8054, 0x3c81840b2055, 0x3c81d40ca055, 0x3e81e40ea055, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x3f81e40ee057, 0x5801c008003081780b8058, 0x1b2059, 0x1f40ea05d, 0x1ba05d, 0x1fc0ee05f, 0x1be05f, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0340140060, 0xd916c2c1c0060, 0x4081f40f2061, 0x4081fc0f2061, 0x7002000e106082f8170061, 0x9241c2061, 0x9601c2061, 0x9741c2061, 0xd85830c0cc064, 0x1b0b07301f80f8065, 0xe6067, 0x3f81e40ee067, 0x1d2069, 0x6c8c18606a, 0x18606b, 0x1de06f, 0x8003c419e0cd06182bc15a070, 0x7c02000f1077033415a070, 0xdb387c02000ec074038415a070, 0x12c07c02000f10740334160070, 0x6d9c162070, 0x7c01e20ee07603a01a0070, 0x7c02000f107703a01a0070, 0x7c02000f107703b01a0070, 0x542070, 0xa801e2071, 0x1b6707e03c80f8072, 0xde06d9c1e4072, 0x1ea075, 0x1ee077, 0x3727b0b07883a4152078, 0x3727b0b07c03981c8078, 0x6d9c1f0078, 0x6f041fc07e, 0x1fe07f, 0x4b8221078837019a0c40510248118086, 0x43a0ce057027811e086, 0x186087, 0x8801a00b00500238118088, 0x8c41a00b00500238118088, 0x11e089, 0x6c826412a089, 0x2a4132089, 0x8841b40ba04f027012408a, 0x8c41b40ba04f027012408a, 0x18608b, 0x8c41b80bc050027412808c, 0xd603b01780b005682a814808c, 0x9703980f106e033418608c, 0x11e08d, 0x33413a08d, 0x33415a08d, 0x76837419a08d, 0x8c41bc0be050027c12c08e, 0x4b20f106803341940c4056828013208e, 0x2bc13e08f, 0x33c13e08f, 0x77837c19e08f, 0x1de07783801be08f, 0x186093, 0x7501e80dc06a8348188094, 0x5a8274132095, 0x7581ec0d806b834818c096, 0x7581ec0de06b834818c096, 0x5b827c132097, 0x6b82dc132097, 0x2fc13e097, 0x384142099, 0xcdd6634142099, 0x5c82d4152099, 0x5c82dc152099, 0x4b824807002e4152099, 0x7c82e4152099, 0x4ba1c007e83e4182099, 0x6c835c1aa099, 0x7083641ae099, 0x7c83841b2099, 0xcdd663413c09c, 0x7e82f415a09d, 0x7e82f416a09d, 0x37417a09d, 0x6e835419a09d, 0x70837419a09d, 0x7e83841ba09d, 0x3bc0fe06f835819c09e, 0x7f830417e09f, 0x37c17e09f, 0x6f835c19e09f, 0x70837c19e09f, 0x7f837c19e09f, 0x7f83841be09f, 0x7002000c105f02f01700a0, 0xf004001c20de06e03601a00a0, 0x1860a3, 0x1a407202d01500a5, 0x5a82b41520a5, 0x7a01f00e907303901900a8, 0x4b20a8, 0x54010007c83d01e20ec06c03401700a9, 0x6a81580ab, 0x6a815c0ab, 0x3d80fc07683901980ac, 0x4ba0ac, 0x3c41620ad, 0x7301fa0f107083341860ad, 0x7883b419a0ad, 0x3dc0fe077839819c0ae, 0x3e80f807a83901a80b4, 0x3ec0f807b83981ac0b6, 0x11404041f20f207883a81b40ba, 0x36ce0bb, 0x8a02000fd07a03b01b80bc, 0x3f41ba0bd, 0x8b02000ff07b03b81bc0be, 0x3fc1be0bf, 0x8083f41e20c1, 0x18a0c3, 0x18e0c3, 0x1960c3, 0x1a60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x35ea0c3, 0x7e83741aa0cd, 0x7e83841ba0cd, 0xdb38a803e010007e83c41d00cd, 0x7e83c41da0cd, 0x7f837c1ae0cf, 0x7f83841be0cf, 0x7f83c41de0cf, 0x70837c1ba0d9, 0x3f41ea0dd, 0x3fc1de0df, 0x4041fe0df, 0x1b6708083c81e20e1, 0x1b66d8583a81cc0e4, 0xdeb6c2c1cc0e4, 0x8083e41e20e9, 0x8083f41f20f1, 0xdb383f81f80f2, 0x1fe0fd, 0x37ae129, 0x37ae12f, 0x37ae141, 0x37ae161, 0x37ae179, 0x440199, 0x462199, 0x4621a5, 0x43a1ab, 0x4621ad, 0x4401af, 0x4401c1, 0x4621c1, 0x4381cd, 0x4421cd, 0x4521cd, 0x45a1cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4421d5, 0x43a1d7, 0x43a1df, 0x4401e1, 0x4501e1, 0x4601e1, 0x4401e9, 0x4581e9, 0x4421ed, 0x4581ef, 0x4381f1, 0x4401f1, 0x4581f1, 0x4601f1, 0x4501f5, 0x4501f7, 0xa844b8248, 0xa804b8258, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x35e9ac9, 0x3725b67, 0xdebe6e80aa0440120064018005, 0xdb, 0x8003841aa0d00618274132060, 0x1b0b1500960186079028810407a029, 0xd8583f818607e, 0x1b0b06181e40d2029, 0x1b6707c83a01a00cd06182b40e004c, 0x25c07001e4072029, 0xd858324186051, 0x6f5f5379ba070837c18607f028813805e019, 0x24808003fc1e20e807083781a00cf066830c09c04c, 0x4001fa0f107403841bc0cd06182e80a204c, 0x1b0bd4d83fc1e20c305681c40a204c, 0x1a9b12c09201fa0f907883401860ba04401c009c04c, 0x4001fa0f107083781a00cd06182b4140060, 0x1b0b078830c130051, 0x342812805702a014406802880e005a029, 0xd85ea6c1e20cc06182b40a204d, 0x6c2f3740f1067830c15207803801800a204e, 0x6c2c18607902a813406a02d0148048014008, 0x6d9f374100070835419e0c304c81800a204e, 0x37afa9bd0a04001fa0f107083601860b805a826411c08803f81800a204e]
def ts : List Step := [⟨0xd85ea6c1e20d806182b00a204d,62,0x9900b30108030806a00d801a402f405b015b0294045003a8101022201d806400af019400d00ac807702b4043c08000860124024c0a1815800d60510081805f00bc0088015800b003e0080002814002840388002003e008e053801f80f3022003fc07f00fd027e0408073013e01d602740300155⟩, ⟨0xd85ea6f37426412e03501980c303f81e40c005802b814405a029,25,0x1460002000800000030024010c023008d007601e403e803a0234044407f00fd000e001000e80770206050c0a58025⟩, ⟨0x6c2f5360f1066030c0a204d,68,0x13803a809c8135025604a4035010902140454053015d014001ec01c80d000fe057001a8159004a052c0ac00e6004404f801580eb02ae03e807d8102023404440020076013a0180002800b00ee056800f8140028400f8023814e007e03cc0710020021e04000430092012601ac0a2005f00bc055408800ff01fc03f40818143⟩, ⟨0x4001fe0f1070834019e0cd06182b40e004e,8,0x25004dc03500960212042807d00fb⟩, ⟨0x3617a9b078830c0a204d,53,0xae0158021005980be01a602580690139026203740930125024e055008280ed0228057c075806200c2057800f81400190043c0a1008600d6026401f005f00bc018002380e202000404010009201260510081803f01e6044007f80fe01fa01d80a70155⟩, ⟨0x11883f41de0ec070837c1a00cf066830c1740b005682a813204c,20,0x184038c05a00b3015e034c02900b1017c037407e80f90164030006400b8023a047c0828147⟩, ⟨0x6d9c1e20e1068033c19a0c305682640e004c,29,0x2a004e00b807300220118022c0aa0161022803a40850097012a013c079810f0200032007600ee01700478091811f024e04e40930058⟩, ⟨0xd85ea6c1e20e1067830c15a051,36,0x1e0030806880f40166013806980d802280520025015200da01c40b1013b024a049c02c00b801dc03e407d807600ba05800a20103021e044007f80fe01fa04000640155⟩, ⟨0x3617a9b07f03c41c20cf06182300e2051,45,0x14f006202140340130025202a0082814a022802a807c80c00204044403b005d02c00510081810f020003200aa806e00e2004809e809e01d6058c00f8140028400f8024814e007e03cc08800ff01fc03f40710020⟩, ⟨0x6d9c1fe0e106182640e2051,4,0x14a03440398075⟩, ⟨0xd85ea6c1e20e1067830c0e2051,21,0x64024602dc05b005902c804500b28100022003fc07f00fd02aa01740b00144020601b80758163⟩, ⟨0xfd078838419e0cd061823409c04c,5,0x12300c8016405b00b7⟩, ⟨0x11607d82000ff07c03b81cc0de06b027c132097,4,0x1e203d806280c7⟩, ⟨0xd85ea6c1e20e1067830c11a051,80,0x2e00f400300da001a02e80080168002c007c0158140005205080a80015007c04f008e00b0011401bc024012b025404b009480630172034406800670212042802580750228059c05b80b60164030007100fa01f604040100141027e0408088803f01e6001c00e8076029c01740b001440206043c08000c800dc026408800ff01fc03f401100af01cc04f804e816601d6058c0aa8147⟩, ⟨0x25c0e783c41c20d006783341860ba0580280118088,13,0xb0017a035c05600a8025804a405500f9016403000710147⟩, ⟨0x1b670e703c41c20de068033c19a0c304e023009c04c,16,0x24e015408380b1022802f4085006500d402c806000fa01f604000798147⟩, ⟨0xdb387381e20e1068033c19a0c304e023009c04c,14,0x938055020e02c408a00dd021205ac05900c001f604000798147⟩, ⟨0x6d9c3e00f207883841be0d0067833411e070,6,0x83809c022802f8084810f⟩, ⟨0x6c2f5360f1070833c186051,74,0x1e80890064010801880400052050803e8151007c029003d814a022801c8038004801a203400850094010a0384035016d015604e009801210150035c0b6006802d405a405780e6004404f804c809d02cc01b807581630190043c05500f90180038807d00fb0200050409f81020222051401f80f3022003fc07f00fd00ec05380aa814300ba05800a20103⟩, ⟨0xdebeb1c3ac0de06182580fe07903701840bc03e,9,0x7b018801f40510040011003e807e0103⟩, ⟨0xd85ea6c1fa0f1074830c15c08803c01840a2017,34,0x70156002400b00a9813e003c039805180910154038801001160222051403b015502c001b004e80710280050801f0048029c00fc07980a5022003fc07f00fd⟩, ⟨0x3617a9b07f03c41bc0cf0618230110051,65,0x106022605c0052816f001e002000d001b0030025001880bd00d401a009c80ac025c04a0093012702460150083814a022803e407d00fb02000408088800a003a01d80a1805d02c00510081806c013a026403880c9003e05000a1003e009002180b700920126053801f80f3022003fc07f00fd01c400800aa8101⟩, ⟨0x6c2c45010107f83c4186051,11,0x29003a00f202000514079811001fe03f807e8147⟩, ⟨0x1b0bd4d83c41bc0cf0618230110051,73,0x7a0070027c01c814d0146024404d817200ee035805800bd01cc008809c80ac015004f8095812a025804a4075806a00fe01300850075022a05c405500f90164030007d00fb02000468088814500ec050c02e81600288040c036009d013201c4064801f0280050801f0048010c05b80490093029c00fc079811001fe03f807e80e2004005540808147⟩, ⟨0x6c2f5362280f807501fe0f1067830c11a051,62,0x3b80c1001a01e8050800c0070027c01c814d0146024405c809b013801fc0b9010a00ea045407c80fc02000468088814500ec050c00b00b7003e05000710020020200ac0a1003e0090053801f80f3022003fc07f00fd02040088073013e01d602e002e81600288040c04e8071010c05b80490093⟩, ⟨0xd85ea6c1e20de067830c11a051,55,0x20801d807e00f001dc0a6808802080204051809100b60140083814a022805d0073002202720490096813e025604a809480eb00ca02e005b00f901f403ec0800119023404440a2811001fe03f807e8076028601740b00144020601b004e8071010c05b80490093⟩, ⟨0x6c2f5360f106f033c186051,26,0x2c00eb024804f809480e600ca02bc056817302ea03e807d807602aa01740b00144020601b004e8071010c05b80490093⟩, ⟨0xd8587a03800fd074830c15c0a804c81840a204c,36,0x9a00d40090023002600f4067015601ca02440a0813f02040458088806c003c02a80a00142007c01200a7003f01e6044007f80fe01fa0388010002c027c039804e8071⟩, ⟨0x6c2f5360f1067830c112051,63,0x700a48024007a029007c014c013005dc0a5011400ce01a009c01330252048402980ee01d604f800f00e6015e02b405500e201f403ec0800020028204fc08101180222051400e807602aa01740b00144020601b004e809900e205000a1003e009002180b700920126053801f80f3022003fc07f00fd⟩, ⟨0xf1070037c1a00cd064030c1600a805002200e004c,21,0x11201ca013c04d00bf027204d0056012f024c049c0918058017003b8075813e01cc03f407f009d⟩, ⟨0xd85ea6c4ba1ce078833c186051,72,0x6800b4072003d016803e0069811400d2028c02780b1013402fc05e80e9027202b008f812f023c0498093812300b002e007700eb005802c80600100028204fc0810118022205140bc817802ec032400f8140028400f8024003f01e6038801001550202026408800ff01fc03f4038805d0288040c0b0014e00ec01a0036008602dc02480498147⟩, ⟨0x2000f107703b01a00cd06182300e004c,6,0x9c81260138015007c80fb⟩, ⟨0x1b0b07e038018607903401780a2038,20,0x10001f801c0087013e00e403f80750228040008800ff0232046808880fe01fa02180490093⟩, ⟨0x6c2f58fa40076038019a0c304c81fc0f206802f0160098038,35,0x33c03b80c3025c01e40630123011a00d803d805a012000dc03e80a2010200ec03f003a01f203e807d80fc020604fc08101190234044407f00fd011002180490093⟩, ⟨0xd85ea6c4b80f1074833c186051,60,0x236015c008810401b801dc03d807800f8005003f817d0294041c08a817c029a00a4051809101f203ec0a28143010605e40bc01760192007c0a00142007c012001f80f301c400800aa81010132044007f80fe01fa01740a2010302c0053803b0022027c0274038808602dc02480498147⟩, ⟨0x6c2f58fa4012e03f81d80e006f834019e0cd06182a413208803c8130070029,37,0x11b00ae004408200dc019801dc03d801200f001f000a007f02fa052c07c80fb0202040c07980860124024c00f81400284038801000830228040008800ff01fc03f40a50147⟩, ⟨0x3617a9b12e03f81e20ec067830c0a2038,70,0x22803d00fc038003f80db01ce034808600f5010202dc02d80540244049009d0138020c033408980a502fe052808a00f901f604000a0813f020404640888143010605e40bc01760192007c0a00142007c012001f80f301c400800aa81010132044007f80fe01fa01740a2010302c0053803b0022027c0274038808602dc0248049817e⟩, ⟨0x3fc1e20ec06f833c19a0c305801c009c04c,2,0x25810e⟩, ⟨0xd85ea6c39c0f1076033c186051,72,0xfc010403f800901ce0250086008100cc016c02b01240270041808980a5029a008401e0180029404500c080f901f403ec080011702320444005008302f205e00bb00c9003e0500071002002aa040404c805d0288040c0b00076006201a00360102028400f8024014e007e03cc08800ff01fc03f4011013e013a01c4043016e0124024c0bf017a⟩, ⟨0x6c2f5361ce078833c186051,84,0x11a023c047009f008800f4070007e019603540408036024402a000c813a02700060069007b013602d803f80f701bc04200870067021401d40538114020e06080bf017a006201a005500f9018003e807d8100028204fc0810119022200740a1806c010605e40bc01760192007c0a00142007c012001f80f301c400800aa81010132044007f80fe01fa01c40430092012605b802e8144020605800a70076⟩, ⟨0x3617a9b078833c186051,31,0x26c087010a022801400bf00eb00b004e4092012b0252060c0bb0071010c05b807c80fb02000248049811001fe03f807e807600ba05800a20103⟩, ⟨0xcdd09702000ff07883841be0ce066830c1600a004401c00a204c,31,0xc0074003300500478054809b024602ac09c0120016a02a005b80d20216009808680f701be01d405500f90180038808080760044039809f009d⟩, ⟨0x36cf9ba12e03c41c20df067033418609903801800a204c,39,0xbc05d80db017803640680028010800cc0830131025e03bc09c8136024a048c028805c00b204140838114030a02bc0730022027c03e407d80fe01e601d804e8099021e04000640147⟩]
def os : List (Nat × Nat) := [(348,0xd85ea6c1e20d806182b00a204d), (349,0xd85ea6f37426412e03501980c303f81e40c005802b814405a029), (350,0x6c2f5360f1066030c0a204d), (351,0x4001fe0f1070834019e0cd06182b40e004e), (352,0x3617a9b078830c0a204d), (353,0x11883f41de0ec070837c1a00cf066830c1740b005682a813204c), (354,0x6d9c1e20e1068033c19a0c305682640e004c), (355,0xd85ea6c1e20e1067830c15a051), (356,0x3617a9b07f03c41c20cf06182300e2051), (357,0x6d9c1fe0e106182640e2051), (358,0xd85ea6c1e20e1067830c0e2051), (359,0xfd078838419e0cd061823409c04c), (360,0x11607d82000ff07c03b81cc0de06b027c132097), (361,0xd85ea6c1e20e1067830c11a051), (362,0x25c0e783c41c20d006783341860ba0580280118088), (363,0x1b670e703c41c20de068033c19a0c304e023009c04c), (364,0xdb387381e20e1068033c19a0c304e023009c04c), (365,0x6d9c3e00f207883841be0d0067833411e070), (366,0x6c2f5360f1070833c186051), (367,0xdebeb1c3ac0de06182580fe07903701840bc03e), (368,0xd85ea6c1fa0f1074830c15c08803c01840a2017), (369,0x3617a9b07f03c41bc0cf0618230110051), (370,0x6c2c45010107f83c4186051), (371,0x1b0bd4d83c41bc0cf0618230110051), (372,0x6c2f5362280f807501fe0f1067830c11a051), (373,0xd85ea6c1e20de067830c11a051), (374,0x6c2f5360f106f033c186051), (375,0xd8587a03800fd074830c15c0a804c81840a204c), (376,0x6c2f5360f1067830c112051), (377,0xf1070037c1a00cd064030c1600a805002200e004c), (378,0xd85ea6c4ba1ce078833c186051), (379,0x2000f107703b01a00cd06182300e004c), (380,0x1b0b07e038018607903401780a2038), (381,0x6c2f58fa40076038019a0c304c81fc0f206802f0160098038), (382,0xd85ea6c4b80f1074833c186051), (383,0x6c2f58fa4012e03f81d80e006f834019e0cd06182a413208803c8130070029), (384,0x3617a9b12e03f81e20ec067830c0a2038), (385,0x3fc1e20ec06f833c19a0c305801c009c04c), (386,0xd85ea6c39c0f1076033c186051), (387,0x6c2f5361ce078833c186051), (388,0x3617a9b078833c186051), (389,0xcdd09702000ff07883841be0ce066830c1600a004401c00a204c), (390,0x36cf9ba12e03c41c20df067033418609903801800a204c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 348 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x50225a12b895b49ba4d526693248ba4111a88d1429a0f506482f4121fd4f747ab3d31e58ed87693b31d1ce4e7253889bd0cea6082fc178cbac59b2c095bcac45602979484a124f0256921c8dc45d2038fb47a23861bc0d886363141860b0c56028e0d985601dc013 else (if page<2 then 0x64a31fd8fac7563831ad8d2c6362eb10d882c3c61c30a5850c27612b0417e6bf15f5afa17cebe65ed2f657b0bd55d72e95734b8e5c6ae2570ab835c0adfd6fab6d5b4ad8d6bab545a72d1567cb3d59d2cc164cb255912c755e2af0576aa014d8a6b51a28a5450a1e else 0x7eabf4df86fc17db3ecdf56fa27cc3e39f18f8b7c4be01eeaf717ad3d55ea2f13787bbe1d12e88736b9adcbce587283929c8ae35718b8bdc38e12708b835bf2df16f6b7adbd2dc76d5b655b20d7c6bdb579a7ed25692348da30d0d68633fd9dcceb653b295940c9d)) else (if page<4 then 0x93ac9d24e726d935c9924c725d925c92648323d91ac8863e71dc8de46ce3631a68d2c68a33919a8c145c22d9133898c4561d10e4871437a1bb0dc86dc3661970c485fc2fa17b0ba85c42921450a084ec25610708284041fe0ef076823c10a07b033819400dfe4fe3 else (if page<5 then 0xac2558eabd54eaa45512a87540a9fd4f6a69531a9754b2a55528a90d43ea15502a80d4029fd4fda7e53ee9f54f8a7bd37a9b54b2a585296931492a4751ea8993f89e5cede7233889c24dca6b53599a9cd4269d34c994cbf25f32f89784bbe5d72ea93d49e64ef276 else 0xbb85dbeedd76dbb5dd4ae9f74eba5dd1ee7d73bb9adcb6e37718b85dc12e076d0b5cda92b2558bac4d61eb0d585))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5525 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5525 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5525 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5525 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 6, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 326) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg326 : ∀ k : Fin 2, 5775 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 5825 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (326+k.val)-5775) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 328) : 5775 ≤ seedRef (i) ∧ seedRef (i) < 5825 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-5775) := by
  have h := origin6Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5775 ≤ i) (hi : i < 5825) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-5775) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 5775+(i-5775)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-5775) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg328 : ∀ k : Fin 3, 5825 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 5898 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (328+k.val)-5825) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 331) : 5825 ≤ seedRef (i) ∧ seedRef (i) < 5898 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-5825) := by
  have h := origin7Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5825 ≤ i) (hi : i < 5898) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-5825) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5825+(i-5825)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-5825) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg331 : ∀ k : Fin 7, 5898 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 5952 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (331+k.val)-5898) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 338) : 5898 ≤ seedRef (i) ∧ seedRef (i) < 5952 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (seedRef (i)-5898) := by
  have h := origin8Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5898 ≤ i) (hi : i < 5952) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh8) (i-5898) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  simpa only [show 5898+(i-5898)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt8 (i-5898) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg338 : ∀ k : Fin 10, 5952 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 6001 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (338+k.val)-5952) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 348) : 5952 ≤ seedRef (i) ∧ seedRef (i) < 6001 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-5952) := by
  have h := origin9Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5952 ≤ i) (hi : i < 6001) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh9) (i-5952) := by
  simpa only [show 5952+(i-5952)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt9 (i-5952) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6001, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs328 : i < 328
  · by_cases hs326 : i < 326
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin6Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs331 : i < 331
    · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin7Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs338 : i < 338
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
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<43) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<43) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State10]
  by_cases h : i<6001
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6001 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6001) hj
    change Sat f (wantedMask (i-6001))
    rw [q]
    exact outGood f good _ hj
