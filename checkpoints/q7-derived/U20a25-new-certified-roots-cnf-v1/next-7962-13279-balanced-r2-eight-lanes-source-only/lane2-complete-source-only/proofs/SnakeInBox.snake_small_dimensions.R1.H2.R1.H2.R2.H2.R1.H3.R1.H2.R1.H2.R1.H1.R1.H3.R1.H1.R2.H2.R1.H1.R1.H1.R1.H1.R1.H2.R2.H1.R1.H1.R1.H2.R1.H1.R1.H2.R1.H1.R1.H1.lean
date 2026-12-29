import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x6c00c004, 0x6eab2ec07201d00b8058004, 0xe005, 0xcd108541c209804801840700300100030010005, 0x13380fc0600290100064010005, 0xcd1046013005801c0080010005, 0xc8044012005, 0x148044012005, 0x16804401a005, 0x23004100c8058022005, 0x6f5c49407202080e806e01e00e8064022005, 0xdebe6884cc24a0508064022005, 0x23805c0208074022005, 0x4a00700300148098022005, 0x6402a005, 0x25006701800a4032005, 0x19a4094026012003801800a404c005, 0xd3765dc2500a804c019c060005, 0x24c06601b00b804e006, 0xc8044012007, 0x148044012007, 0xf804401e007, 0x5c01e007, 0x8c00e006e02000c8050022007, 0x4600b00380100064028007, 0xf806402e007, 0x9c02e007, 0x3380a404e007, 0x334411804c024c0b003801b8080014008, 0x4400600200088038018008, 0x4400a00300100044018008, 0xcbb04401200500180080018008, 0x4400a0030010004401c008, 0x46007002000c8058028008, 0x4600c20490208064028008, 0xcd1046013005801c0080028008, 0x4600b0038010006402c008, 0x4a00700300148098048008, 0x4a00d004101800a4048008, 0x5200d0058028012408c008, 0x930148064014009, 0x9302480a4014009, 0x112009, 0xdeb824c0d0030014808003200a, 0x3344118064824c12208902c00dc04000a, 0x1a00b, 0x69bb3a200b, 0x34d800b, 0x49411901e00e804001e00e805002200c, 0x49421001e00e804001e00e805002200c, 0x24a08e01c80ac05401e00e804001e00e805002400c, 0x23802000e806802800c, 0x16807402200d, 0x11a00d, 0x19d0060828403c010, 0xcbb6524120010, 0x65d8120010, 0x122011, 0x126013, 0x74032015, 0xea015, 0x5b80fc06e017, 0x99c07e017, 0xcd265dc130018, 0x6688130018, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x132019, 0x19d0060828403c01c, 0xcd106701780a004d025011801c, 0x668813801c, 0x19d00cf03781820b7050026812c01e, 0xcdd668c13c01e, 0x674013c01e, 0x2080fc05e01f, 0x2080fc06e01f, 0x2080fc07601f, 0x3f810407e01f, 0x60810407e021, 0x4a00d003801800a404c024, 0x37afac8d4d86401600a0048823811007101e00c005a024, 0x14a025, 0x5b80fc06e027, 0x1a40ce027, 0x14e027, 0x34dc0a801d00b8058028, 0xd6469b819c0a804801840a2028, 0xd3702a00d6028, 0x1a4006082c4122028, 0xd376744150028, 0x69b0150028, 0x3881a4092029, 0x3c81a4092029, 0x3881a40ce029, 0x3c81a40ce029, 0x3c81c40d2029, 0x1a6ece880e805c02c, 0xd3600e805c02c, 0x3e81c40da02d, 0x2080fc06e02f, 0x33a024a0a002841320800308104070030, 0x5c010007103701a00a0030, 0x60810407e031, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xfc076037, 0x3f810407e037, 0x99816e037, 0x5e010007903a019c0b0038, 0x6c8c2f00ea04001e40e406f03501a00b0038, 0x60810407e039, 0xd37690417403a, 0x5f010007d03d01d00d803c, 0x60810407e03d, 0x60820408203f, 0x17e03f, 0x494040, 0x1bc0ce047, 0xd4e69b4190048, 0x6a68190048, 0x3881840a2049, 0x3881a40ce049, 0x7081840b2051, 0x2f008003c81d80d0058, 0x7081840ba059, 0x1b2059, 0xd91024c0e605a, 0xe605b, 0xd91038010c060, 0x1b24d638380126060, 0xf004001c20de06c0340140060, 0x998494060, 0x8083841b2061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0xda76c841cc066, 0xda86c8c1cc066, 0x3c81c40d2067, 0xd6067, 0x1dc0de067, 0xe6067, 0xd9083e01e00ea03c01c80e006a, 0x36f9b4d07803a80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x69bb3a206b, 0x34d806b, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0x6dfc1e4072, 0x6ea3642072, 0xea073, 0xd926b1c126073, 0x1ee077, 0xdd56c841f0078, 0xda86c8c1f0078, 0x6dfc1f0078, 0x9281f607b, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x3100c80540240112086, 0x6520114086, 0x21c07083041500a004c824c120086, 0x34c0e605702a014e086, 0x126087, 0x3300b80500264126088, 0x7201d00d80680324188088, 0x4420ea05d02b815808a, 0x12608b, 0x6701780a004e826812808c, 0x18c06602b012008d, 0x67817c0a004f826812c08e, 0x2bc14e08f, 0x2c415e08f, 0x608284132091, 0x60828413e091, 0x708304142091, 0x6082c415e091, 0x788304162091, 0x708344192091, 0x7883841a2091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x3300f90708280132093, 0x136093, 0x166093, 0x1ae093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0xdb03d817c0b805b82c814c096, 0x60828413e099, 0x708304142099, 0x708364192099, 0x8841f40be05e02ec16409a, 0x49609a, 0x70830414209d, 0x70830414209f, 0x70837c19e09f, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x1c008003fc1c00c105e02e01600a0, 0x3941520a5, 0x39415a0a5, 0x17a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x1ea0a5, 0x2c415e0a7, 0x7c02000f107603a01a00b0, 0x3041720b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x7f83f41f60bb, 0x4940c0, 0x7d82020f707303841ac0c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x7f83ec1ee0df, 0x9984940e0, 0x1ce0e5, 0x1d60e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x418111, 0x42a111, 0x37ae111, 0x41a119, 0x42a119, 0x37ae119, 0x37ae11d, 0x428127, 0x41a129, 0x422129, 0x428129, 0x37ae129, 0x37ae141, 0x37ae149, 0x418171, 0x37ae171, 0x420179, 0x37ae179, 0x37ae17d, 0x44a189, 0x44218d, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x43819d, 0x44219d, 0x45019d, 0x46219d, 0x43a19f, 0x44019f, 0x45a19f, 0x43a1a7, 0x4621a7, 0x43a1b7, 0x4401b7, 0x4621b7, 0x4381c1, 0x4481c1, 0x4501c1, 0x4581c1, 0x4621c1, 0x4521c9, 0x4381e1, 0x4521f1, 0x43a1f7, 0x4381f9, 0x4601f9, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3699b21, 0x364bb23, 0x369db23, 0x36f9b23, 0x3755b7f, 0x37adbab, 0x8c010407001d00c8058028008, 0x21d075030417c0ba058828013e093, 0x4600b00380100074032016, 0x12804980e006002d014809803200a, 0x1a6c02080fc06e02c, 0x10107082f81700a004f8264126061, 0xfc04001f20f407283841920b8, 0x6d40126073, 0x69b01c20c104f824c0c203f, 0xdd56df74d8093, 0x36fbb4f0be03e01e40f007502000fa07a03901a807802d, 0x34d80e1060827c12603f, 0x6d4b64610007c83d01d40e106e82f81780b8050027c126061, 0x36fdb230b803a810007903881b80a0030, 0x8003c01d40e1060827c12603f, 0x6eaf6460fc07502000f20720320160082038, 0xd3604a01500a104980fc06e026]
def ts : List Step := [⟨0x69b84ce0e1054028412603f,31,0x4d8019003d006c00a801d006400ba00c00250042024e013402600d801ae02f0069812a00a401d803980ea008001b8027806700da01e406b00c6⟩, ⟨0x3a816e0a8050824c0c003f,19,0x5180960100025c04d404300f3026202140a3805600da022005800d6018c04b409780c9⟩, ⟨0x69b01500a104980fc06e026,21,0x3d008400cc01b00d201fc012001c004d0250051809d012b00a401d8075006e009e01e406b00c6⟩, ⟨0x37af9d0050826012607203080fc06e016,26,0x178000006800640220045007a04e00060042009000e0094003c0168014803b007301d401b8027807901ac031807d00fb⟩, ⟨0x66932ec12804c024c12003f0148098014009,10,0x1d001600020048039806a00f203a806b00c6⟩, ⟨0x69b81500a104c024c0c203f01b8098048016,31,0x2ec026014b0082010809c802700c80174018014a025204a8039806a01d401b8027806700f2035806300a30262032c0800135019804b80960149⟩, ⟨0x1a6e13382dc1500a1049818407e024,36,0x3c00b0039024e009c026005d006002e80690068029804040800135019804b8096014900ac013c020006d007802b405a00b0025401dc039806a00f203a806b00c6⟩, ⟨0x334812804c024c12003f014809804800a,10,0x20814b0054009c039806a00f203a806b00c6⟩, ⟨0x67441ca0a504c024c12003f,40,0x72002400980280000015c00e814e01160400051813502620330065812e013404b002e809b006004ac01e00ad016802c00468129025404b409780c901e401a803c80ea01ac031802a80dd⟩, ⟨0x6f5c1c206101c00c004001f00c8050022007,7,0x8803f8017002a006807b80fa⟩, ⟨0xdebe6884cc0a1049818407e01f,27,0xd401780020000054000680fb00780148039806a00f200e409380bc015a02d0058003d0084034c02500d701e003a806b00c6⟩, ⟨0x19a2070826012006703080e00600290100030010005,4,0x1fe00140088042⟩, ⟨0x1ca0b7052828412603f,57,0xf801ea04d800f801b002e00040a9008c013000d8015013f00ca0178018809c025804b8066013502a200f401c804e00a001080250127009a04a00a780d801ae02f006980f0029a052006680ad016802c0046812d025e0324079005200e601a803c80ea01ac031802a80dd⟩, ⟨0x82038018008003e01d00c8044018007,8,0x1f003d409b001f0036005c00a803d⟩, ⟨0x33a00e1049818407e01d00c8044018007,23,0x1fc012802001f403dc09a80cc025c04b00a0804d02a80148039806a00f203a806b00c60250011c00a803d⟩, ⟨0xdebe6881c206102080e006002000e8064022007,10,0x11007f0030009409b00fa01ee011c00a803d⟩, ⟨0x33a00ea070824c0c203f00e8064022007,26,0x1804e00a004f40268099027c0270096012e019804d009a8156006c0554029007300d401e407500d6018c049c0940004⟩, ⟨0x6eab3a00e5070829412606101f8064022007,33,0x7f0044009807b00f901fe009c00e808c0036005c04c004d027e04f802f009c025804b806600cd01e40234029007300d401e407500d6018c015406e8015⟩, ⟨0x4602200e103080e006002000f8064022007,6,0x3f80260044006c00b8015⟩, ⟨0x1a6dcbb04401e80e507082f01700a004e824c12006102c80fc032008,29,0x113024c02d409e00ec006e01ec04f80210086011803f80c1019404bc06480f200a401a803c80ea01ac031809980a30262032c097012c⟩, ⟨0x67401ca0e105b829412606101f8064022007,47,0x450025811001b202d402d0037004e008800f801c003000980ad0141009a056408000fa01ee04d40ac004a02ae030406100e5025a04bc06480f200a401cc035007901d4035806300e201be015406e8153024e04a001d8015⟩, ⟨0x33a00e507082dc14a09301f8064022007,37,0xb60092033c08881090094045401e804b0032036807d00ab026a0330097012c02820134027806f00da02200ad80c101840148039807901d4035806300df01bc054c094003b⟩, ⟨0xce806781c20b7050024c07e037,15,0x33009700ab025803680a0804b009a013c03780c200f203a806b00c6⟩, ⟨0x67401cc0e105e02dc1500a004c824c12003f,27,0x2b005880c30210043408e80db01c602bc075806b00d8057409201170232045005700b00190030806380e501d403580630078⟩, ⟨0xd4e69b41900930308064028008,10,0x9a80fa01980090097007b025801e406b00c6⟩, ⟨0xd3666933440e1054026012606101f80e805c0260120044014005,16,0xa03fc005014e00ca0178029007300d401e407500d6018c00ec0040042⟩, ⟨0x34db9a207a03941c20bc05c028013009303080fc022005,22,0x25000e02b4020400380fb01f403dc09a80cc025c04b0029007300f203a806b00c6024e00ec0040042⟩, ⟨0xce803d01ca0e105e02e01500a004c024c07e0360120044014006,35,0x5007e0152000a00280b00065009c0140026813e00bc0584044006d025204a8096812f019203c8029007300d401e407500d6018c00ec0040000016800f00210128⟩, ⟨0x19d0072838416e0a504980fc02200a,33,0xcc025c04d409600fa00bc002c003003f00e00588004000002b801080af003b007802d007280f100a401a803c80ea01ac031807100df00aa03740a98128⟩, ⟨0x69b73440e507082dc14a09301f8064010005,49,0xe3015e036c03581200230046c093013c01d8027c023015f011000fc0200023000e004005800c2018e032807280f1025e0324079007800a401cc03c80ea01ac031807100df01ba054c0238133014604c406580fa026a0330097012c⟩, ⟨0x34da0f407283841780b8050027c126091030816407e019,25,0xdb024002f80930144027803b003d809f0086011806500ea01ac031809780c901e401e009980a30262032c097012c⟩, ⟨0xd36e7401e80ec07403941c20bc05c02a0140093048818407e02400c805c010007,52,0x246039008900c0017c03400a2014201d8027c0250071007a00f801281650116016c013804d0038006c06080ca011a04b409780c900f0014803b807300d401e407500d6018c04a0023813301e803c80518131019603e80800106026a0330097012c⟩, ⟨0x1a6dce809981ca0e105b829412609101f8064010007,48,0xd8039808d80ab024c014409e00ec009a01ec04f816500860118013016600e0022006100c70194039409780c901e401e0029007300f203a806b00c601c4037c02a80e001c203740a98133014604c406580fa026a0330097012c⟩, ⟨0x69b73a00e507082dc14a09301f8064014008,37,0xc00288021c09100da01dc020808a004d015600780ae804f00de0228036816700020590079005200e601e407500d6018c054c01d0163024e04a002380fa026a0330097012c⟩, ⟨0x6eaf3a00ea07082f016e0a0049824407e037,17,0xbe01b6051008f80ee022c0134055815d009e01bc03c80e501d403580630078⟩, ⟨0x4001e20ec07403841820be05e02e0140091,6,0x91811e01c8036c06000be⟩, ⟨0x1a9b080039416e0b0052824c12208803880fc06c02d,31,0x2e0057805400d6042808b8119023e047006d80b00184031c07280f1019203c803c007600d401e407500d6018c037c02a80dd02a604d4066012e⟩, ⟨0x10e839817c0b705702a0126036,11,0x2bc0358117023202c006100c701ca03a806b00c6⟩, ⟨0xdbe85e01fe0f707902dc100072038819c0c2019,6,0x400090008c027c07300a4⟩, ⟨0x1a9bce804001ca0e105b829412609104400fc050019,62,0x7480d5028a011808d009f00d803a00b6812502d801d005e805c02d60164055804e00a00144026809e028805a806100c701ca03c403c007700e601e407500e201c00384099810601400328045805b01ba04b409780c901e804d404680a30262032c044006d02d20330097015301be03c806b00c6⟩, ⟨0x34db9d0072838416e0a504980fc03200a,34,0xa28046013e03b0076816e011001b40b4802a005805a0051813102660330065812e02580328079008d00ee01cc03c80ea01ac031806f81530074058c0938128⟩, ⟨0x6c8c2f80f007282000fa07a035019807802d,10,0x3a80660144025c045808f011a03c404d00f2⟩, ⟨0x6c88126073,2,0x418084⟩, ⟨0x6eac1ca0e105b829412609103f01a807e03601680a403200a,55,0x3a0073014002e205c005480e90150035405980bd01b6049408e009802320468047006b00ae01600b5002701dc00b40838100015604d405a00c2018e032806680e501e403c403c005200ee01d8039806a00f203a806b00c601c4037c02a80e001c203780a9802a⟩, ⟨0x19a208c024c0b003f00f8064014008,11,0x400d8007004c0148039807901d403580630047⟩, ⟨0x37559a207a03a01c20b704981a007e029012007c03200a,32,0x236049803600e701cc0294023008202e603e407700ff015400a001680c2018e0334072807800a401a8075002a00a20220036804f00f2035806300ce⟩, ⟨0x19d0072838416e0a504980fc03200a,41,0x16a01d80274052806100c405d00460098027e05c8032804e00a00144027804d0282017804e016f019a01e407280ea01ac0318079008d00f0038806f805501c0038406e81530074058c0938128⟩, ⟨0x1baad3603b01d00e105f02f01700a004982440f0070,9,0x16a01d80274052813f019a03a806b00c6⟩, ⟨0x1a6c07603a81d00e105e02dc14009904982440d206701f80a404801f,32,0x23201b008580e601620250016016a004e03b808000ab026a05d8030806200ae030806380cd01ca01e0039806a01d4013c028807901ac03180498091⟩, ⟨0x2500b7050026412606801f80d8052024,18,0x8c810b00d602c402c002c00a600a006100c701ca01e0039806a00f203a806b00c6⟩, ⟨0xd4d03a01c20c405c028013209304880a4014009,9,0x121016402fc06a010e00f802c4015802c⟩, ⟨0x6642000e605f02f016e0a8050024c122036,10,0x6d80bd023e05b0087810b01ca03a806b00c6⟩, ⟨0xd3603941c20b7052826412609103380fc05201f,51,0x1a4049007d010001f004100a501860310062817a012a05a809700ee027e03300828103015404d407f00fd020005e00bb813001ca03c8078807800ee01a807500df00aa038007080dd02a60144044006d009e01e406b00c60122028404980cd⟩, ⟨0x3941c20b7052826412609103380fc05201f,32,0x12c01840b5017801dc0400055813502640330065812e025805ec05000910126032807280ea01e401e006f805501c003840a9804f00a201e406b00c6⟩, ⟨0x6b1c1f00f005b828013209301f80d8052024,13,0x63013c05e004f80a00200028c09a81310266033006580ca⟩, ⟨0x4001ca0e105b829413209304880fc05201f,36,0x12c029c02f806002f0040009a813f0130027003e012c025c05f406180c502f405a807280ea01e401e006f805501c0038406e8153009e01e406b00c6011c05f006680f1⟩, ⟨0x1ca0e105b829413209304880fc05201f,22,0x75806c0248046408580c4011205f8044006d009e032006100c700f2039407500d6018c03c403c0153⟩, ⟨0x19d007603a81d00e105e02dc14009f04c824c12203f,15,0x5100b5013b011001b40b480cc025c04b00a080e501d403580630078⟩, ⟨0xce803941c20b7052824c07e00a,65,0x14300e401f4048007b0104029806180c4018a025804c817a02d4022c05000ee020c041005180ab026a04c409900cc019604b804d012c0110016c02f006d02fe0144027804d030001080ba803a02c60328072808d01e204b409780c901e401e003b807300d401e407500d6018c037c07000e101ba054c0938128⟩, ⟨0xdebea734db9a20cc02e014009904982440e206703080fc06e00a,21,0x7a005201a403e807e00f600b8016008201620310029007700d401e407500d6018c03e80810104⟩, ⟨0x19d00cc84001fe0e507002f81780b7054028012601e,26,0x7780d101aa02bc09b80b901b802dc025811f022e046408a010f0218042c05800c2018e039407500d6018c03c8078804d⟩]
def os : List (Nat × Nat) := [(327,0x69b84ce0e1054028412603f), (328,0x3a816e0a8050824c0c003f), (329,0x69b01500a104980fc06e026), (330,0x37af9d0050826012607203080fc06e016), (331,0x66932ec12804c024c12003f0148098014009), (332,0x69b81500a104c024c0c203f01b8098048016), (333,0x1a6e13382dc1500a1049818407e024), (334,0x334812804c024c12003f014809804800a), (335,0x67441ca0a504c024c12003f), (336,0x6f5c1c206101c00c004001f00c8050022007), (337,0xdebe6884cc0a1049818407e01f), (338,0x19a2070826012006703080e00600290100030010005), (339,0x1ca0b7052828412603f), (340,0x82038018008003e01d00c8044018007), (341,0x33a00e1049818407e01d00c8044018007), (342,0xdebe6881c206102080e006002000e8064022007), (343,0x33a00ea070824c0c203f00e8064022007), (344,0x6eab3a00e5070829412606101f8064022007), (345,0x4602200e103080e006002000f8064022007), (346,0x1a6dcbb04401e80e507082f01700a004e824c12006102c80fc032008), (347,0x67401ca0e105b829412606101f8064022007), (348,0x33a00e507082dc14a09301f8064022007), (349,0xce806781c20b7050024c07e037), (350,0x67401cc0e105e02dc1500a004c824c12003f), (351,0xd4e69b41900930308064028008), (352,0xd3666933440e1054026012606101f80e805c0260120044014005), (353,0x34db9a207a03941c20bc05c028013009303080fc022005), (354,0xce803d01ca0e105e02e01500a004c024c07e0360120044014006), (355,0x19d0072838416e0a504980fc02200a), (356,0x69b73440e507082dc14a09301f8064010005), (357,0x34da0f407283841780b8050027c126091030816407e019), (358,0xd36e7401e80ec07403941c20bc05c02a0140093048818407e02400c805c010007), (359,0x1a6dce809981ca0e105b829412609101f8064010007), (360,0x69b73a00e507082dc14a09301f8064014008), (361,0x6eaf3a00ea07082f016e0a0049824407e037), (362,0x4001e20ec07403841820be05e02e0140091), (363,0x1a9b080039416e0b0052824c12208803880fc06c02d), (364,0x10e839817c0b705702a0126036), (365,0xdbe85e01fe0f707902dc100072038819c0c2019), (366,0x1a9bce804001ca0e105b829412609104400fc050019), (367,0x34db9d0072838416e0a504980fc03200a), (368,0x6c8c2f80f007282000fa07a035019807802d), (369,0x6c88126073), (370,0x6eac1ca0e105b829412609103f01a807e03601680a403200a), (371,0x19a208c024c0b003f00f8064014008), (372,0x37559a207a03a01c20b704981a007e029012007c03200a), (373,0x19d0072838416e0a504980fc03200a), (374,0x1baad3603b01d00e105f02f01700a004982440f0070), (375,0x1a6c07603a81d00e105e02dc14009904982440d206701f80a404801f), (376,0x2500b7050026412606801f80d8052024), (377,0xd4d03a01c20c405c028013209304880a4014009), (378,0x6642000e605f02f016e0a8050024c122036), (379,0xd3603941c20b7052826412609103380fc05201f), (380,0x3941c20b7052826412609103380fc05201f), (381,0x6b1c1f00f005b828013209301f80d8052024), (382,0x4001ca0e105b829413209304880fc05201f), (383,0x1ca0e105b829413209304880fc05201f), (384,0x19d007603a81d00e105e02dc14009f04c824c12203f), (385,0xce803941c20b7052824c07e00a), (386,0xdebea734db9a20cc02e014009904982440e206703080fc06e00a), (387,0x19d00cc84001fe0e507002f81780b7054028012601e)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 327 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1cd0d846a63261868b2058e2b0131091443a21a10c085c42a21410207d83e61f10e307143861ae0d4067c3381990c586082fe17a0ba05cc2cc15e0ac85542a414d0a5050027e12b07d83c41ac0b704d024411a08103f81bc0b2058027811806602400f802000a003 else (if page<2 then 0x4379fa4fa47c93e39ed8e9e72838f9c24e0e6eb3691b1cd8c6b83481a34d1067a33a98e8c5462030617ccb8a5c42de16ecb745b32d91660b2c58d2c115ecab65582a9153ca5a51128693d89544a6251928093249724b11a08c444c2000fe87e43ee1f40f0077c39d else 0x61830a984ec1b60bb03d7d4be95e4ae9d722b825bb2ce9638ad0535a9714aea4f524a92148aa34511a885440a1c501a8013fc9fb4fb27a93d29da4ec272138e9c64df26f53789b74d1267d33a99b4c9264531096f4afa5752b094549b24b524c8f8475a3911ae8d1)) else (if page<4 then 0x80b40560290107ff3fc5fdefed7f23f89fc0fa57d23e29f0cf737b7ba41d1ee8e7463a2dcc4e51726b91dc70e126c5b5ddaecd756b8b5b1ad0d3969c34cda5ad1f68333859aaccb66132f992ac6763331918c6c61630317d8bcc5c62c313d898c4b625312588ec37 else (if page<5 then 0x9754b825812a194e4a4649124191e48223831c08dc46de36d1b58d546a634f1a58cf46723331988cb45ea2eb16f8b64546249114889c44a22310f88444122070f6878c3a61cd0e5872438a1c10df86bc35a1ab0d4869c33217b0b8854426e13108e8454112065018 else 0x4d0a67b3389904c726152f9))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4546 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4546 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4546 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4546 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 54, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4546 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 310) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4546 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4546) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u25Bank8602) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg310 : ∀ k : Fin 4, 4599 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 4698 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (310+k.val)-4599) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 314) : 4599 ≤ seedRef (i) ∧ seedRef (i) < 4698 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4599) := by
  have h := origin2Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4599 ≤ i) (hi : i < 4698) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4599) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4599+(i-4599)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4599) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg314 : ∀ k : Fin 4, 4742 ≤ seedRef (314+k.val) ∧ seedRef (314+k.val) < 4809 ∧ seedMask (314+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (314+k.val)-4742) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 314 ≤ i) (hi : i < 318) : 4742 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4742) := by
  have h := origin4Pg314 ⟨i-314,by omega⟩
  rw [show 314+(i-314)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4742 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4742) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4742+(i-4742)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4742) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg318 : ∀ k : Fin 3, 4809 ≤ seedRef (318+k.val) ∧ seedRef (318+k.val) < 4872 ∧ seedMask (318+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (318+k.val)-4809) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 318 ≤ i) (hi : i < 321) : 4809 ≤ seedRef (i) ∧ seedRef (i) < 4872 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-4809) := by
  have h := origin5Pg318 ⟨i-318,by omega⟩
  rw [show 318+(i-318)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4809 ≤ i) (hi : i < 4872) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-4809) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4809+(i-4809)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-4809) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg321 : ∀ k : Fin 6, 4872 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 4932 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (321+k.val)-4872) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 327) : 4872 ≤ seedRef (i) ∧ seedRef (i) < 4932 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-4872) := by
  have h := origin6Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4872 ≤ i) (hi : i < 4932) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-4872) := by
  simpa only [show 4872+(i-4872)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-4872) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4932, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs314 : i < 314
  · by_cases hs310 : i < 310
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
  · by_cases hs318 : i < 318
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs321 : i < 321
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
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7]
  by_cases h : i<4932
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4932 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4932) hj
    change Sat f (wantedMask (i-4932))
    rw [q]
    exact outGood f good _ hj
