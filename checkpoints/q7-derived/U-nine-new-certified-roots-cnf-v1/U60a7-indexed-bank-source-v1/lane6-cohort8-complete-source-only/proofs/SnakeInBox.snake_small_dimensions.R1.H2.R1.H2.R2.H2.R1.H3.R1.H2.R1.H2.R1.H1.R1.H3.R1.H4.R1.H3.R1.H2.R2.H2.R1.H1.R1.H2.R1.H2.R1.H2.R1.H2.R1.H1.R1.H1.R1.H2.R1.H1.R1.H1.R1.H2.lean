import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x32807400c004, 0x7c00c004, 0x22c00c004, 0x118839c00c004, 0xd7a888400c004, 0x10e004, 0xdeb89200ca05501a8030010005, 0x6f5c09e04d0178080010005, 0x6f5c0aa04d01a8090010005, 0x6f5c49005502680d4010005, 0xa4012005, 0xb401a005, 0x13401a005, 0x37ae04401680a4028005, 0x2a80d402a005, 0x11402a005, 0x9602b00d803c01800b4048005, 0x1680a404a005, 0x1a80a404a005, 0x1a80b404a005, 0x4a00d003801680a404c005, 0x4c824809401a00c003801a80a404c005, 0x9401a00ce03801b80b4052005, 0x4a00f206701b80b4052005, 0x97025806c01e00b4052005, 0xd2085200e406102a8124052005, 0x37ae05502480d405a005, 0x4b018207d036010405a005, 0xdeb89700fa068032811005a005, 0x2a812408a005, 0x2a813408a005, 0x32813408a005, 0x29006702c0134092005, 0x29006802c0134092005, 0x9702900650308160092005, 0x5200f20680328184092005, 0x1b80a404e007, 0x3380a404e007, 0x2b812408e007, 0x9401a00700300148098048008, 0x5200d00580248118088008, 0xa401a00ce05702a8124088008, 0x5200d006102c012408c008, 0x5200d005802a8134092008, 0x5200d006502b8134092008, 0x5200d005702a813c092008, 0xa204c0218052009, 0x12c07883b419a03c01800b404800c, 0x4b015806c01e00b404800c, 0xa603300fa065030813408800c, 0x13405a00d, 0x9a02d00e803c01c00d4048014, 0xdb382d010207e01c00d4048014, 0x12a015, 0x13008a0430078038018, 0xbc02000f2068032818406a019, 0xa002000fe04101e00e006e020, 0x50010004101f00f0070020, 0x50018007f02080f0070020, 0xb0038010006102c015409a020, 0xb0038010006102c015c09e020, 0x1a9d0b003801ac0ce04001840b0020, 0x60810407a021, 0x184082021, 0x142021, 0x68ff3760f807901e0074022, 0xcf466ec144022, 0x35ea023, 0xdeb81f40f206c0328110052024, 0x6f5c10207d0340194088024, 0x1a80b4052025, 0x14a025, 0x1b80bc052027, 0x3380dc052027, 0x1dc0ce027, 0x14e027, 0x6a01e20c90548298148028, 0x66ec3500f10648298148028, 0x4b2028, 0xc405a029, 0x1a1509402a414e08703400d4060029, 0x2080e406a029, 0x3c80e406a029, 0x1af512e05e00f8079030816006a029, 0x5e00fe079032816006a029, 0x3c80e406e029, 0xbc01e40e806802c015c06e029, 0x4b80c00300104072029, 0x3c8104072029, 0x5200ca0580278124088029, 0x5200ca05802a812408c029, 0x6b242900d60320184092029, 0x1a4103901a4092029, 0x348207903901a80d2029, 0x5c82a414a029, 0x1b670f803e41e40f10760340152029, 0x960152029, 0x6b01e20cd05e02b414802c, 0x67a415802c, 0x4ba02c, 0x97006202d, 0x2080f406a02d, 0x3e80f406a02d, 0xdeb81e40d0065026811006a02d, 0x3e81b409a02d, 0x7682b414a02d, 0x67a415c02e, 0x3f810407e02f, 0x82031, 0xda03d01700b50590290128034, 0xda03d01780b805a82c8128034, 0x6854168034, 0x4ca034, 0x3c81d40aa035, 0xbc01fc0f206803381840b0035, 0x3c81d40ca035, 0x3e81e40ea035, 0x685416c036, 0x3c81dc0ce037, 0x3f81e40ee037, 0x12e05e010007903281600aa038, 0x5e00f207603a01a00b0038, 0x5e00fe07903a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x172039, 0x1a410e004001700b5056828008003a, 0xcdd832009003a, 0xcdd833009803a, 0x1ac7d2083580ac03a, 0x36179bb04301f80f803a, 0x6a6b37603a, 0x3b, 0x17a03d, 0x17e03f, 0x4900e505482940c0040, 0x4900fd06082f40c0040, 0x26412e09200c0040, 0x88c2000ff07883a01a00c105c02800e0040, 0x1b670e003f01e40c105c027c0f0040, 0x1b930e003c41820bc05c02800f0040, 0x11407002000c105f02e010e040, 0xd2087002000bc05a82a4140040, 0xe004001fa0c105c02b4140040, 0x1b670e003c81ba0c105e02e0140040, 0x7002000c105e02e0140040, 0x4b80e006082e4152040, 0x66ec180040, 0x26412e09201c0040, 0xd7a82040c2041, 0x1b6704081e40e4041, 0xd7a8380102041, 0x304142041, 0x924182041, 0x33813c092047, 0x18e047, 0x6904190048, 0x11083b01b80d0067033411804c, 0x7301e20dc066831015a04c, 0x1a9d0e603b01ca0e106a834015a04c, 0x6a7419804c, 0x3e81b40ca04d, 0x96419a04d, 0xd4e87c02000f1074039c0e004e, 0x1a9d077839c0e004e, 0x8b41dc0e806783341920c6058028010e04e, 0xd4e87381fe0f106b834010e04e, 0x6a7419c04e, 0x6b241a8054, 0x6b241ac056, 0x510218100058, 0x4081e40c2059, 0xd7ae904190059, 0x1b2059, 0x1b67d85e9042000f907903a01c20d805c02800e0060, 0x1af5d1f87c42000d8068033410e060, 0xf004001c20de06a8340140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06e0340140060, 0x26412e0920180060, 0x6bd41c0060, 0xd7a82040f2061, 0xd7a83e0102061, 0x6bd40cc064, 0x6bd41c8064, 0x1b40d2065, 0x1d40da065, 0x3e81e40ea065, 0x1ca065, 0x6bd41cc066, 0x36ce06b, 0x2040fa06d, 0x1da06d, 0x8003c41d00e706802e016a0ad0548298110070, 0x4001e20e807283401700ad0548298110070, 0x22908003c41ca0c906302c0110070, 0x7042000fd07883a01ce0e40680324110070, 0xf804001e20e506802b4152070, 0x10007c83c41ce0d806482e0152070, 0x1b670f804001fa0f10728340152070, 0xf804001fe0f10738340152070, 0xe484001e20e8073834015a070, 0xf803fc1e20ec0740340160070, 0x23007903c41dc0ea0740384160070, 0x7f83e41e20e706c034016a070, 0x1b6711603e41e40e806c0340170070, 0x46010007f83e41e20e80728340170070, 0x36ce10007e83d01d80e806e0340178070, 0x6bd43e0100074033c19a070, 0x6d9c3e0100074039419a070, 0xdb387c02000fd07403941a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x1b6704081e40e4071, 0xa801e2071, 0x1b6707e03c80f8072, 0x35ea073, 0x1ea075, 0x6d9c1f0078, 0x1f2079, 0x6bd40fc07c, 0x1fa07d, 0x6bd41fc07e, 0x6f041fc07e, 0x1fe07f, 0xd7a83e01c0081, 0x6082e0152086, 0x1af50e403a01b00d00668324110087, 0x1af50f883a01c20d50680324110087, 0x1c807883a01ce0d50680324110087, 0x2a4112087, 0x116087, 0x27c11e087, 0x33c11e087, 0x126087, 0x1108278138087, 0x1140278138087, 0x1140304142087, 0xd7a86a01e20b805b82a4148087, 0x5b82a414e087, 0x7382a414e087, 0x31c14e087, 0x67832418e087, 0x11103c81d40e806c0334192087, 0x11483f41f20e406c0340192087, 0x3900f10738360192087, 0x8c41a00cd060827411c088, 0xd403a01700b00548298148088, 0x8003e41ca0d50680324170088, 0x22d070828412408a, 0x2f413a08d, 0x2f413a095, 0x492098, 0x6bd4142099, 0x6082e4152099, 0x7c83841b2099, 0x3780fc05e82d015809c, 0x6082f415a09d, 0x6082f416a09d, 0x7e830417a09d, 0x37417a09d, 0x6082fc16e09f, 0x7f830417e09f, 0x37c17e09f, 0x7002000c105f02f01700a0, 0x3841820a1, 0x35ea0a3, 0x6a01e20c905c02a414c0a4, 0x13206d01e80bc05c02d41640a4, 0x8881e80ec07403941880a4, 0x11083f41d80e807283541920a4, 0x7282b41520a5, 0x7282d41520a5, 0x1a407202d01580a5, 0x150039416a0a5, 0x39418a0a5, 0x10e83e41e20e7067831816e0a6, 0x3c41620a9, 0x6082e416a0a9, 0x8841e20e506a833416a0a9, 0x6082e416e0a9, 0x7c83041720a9, 0x7201d00d806803241880a9, 0x3900e5066832418c0a9, 0x3900f106c032418c0a9, 0xd7a83c41d20a9, 0x6a81580ab, 0x4ba0ac, 0x7883b41ca0ad, 0x7f830417e0af, 0x7883bc1ce0af, 0xf804001e20ee07603a01a00b0, 0x6c816c0b3, 0x3e80fc07a83901a80b4, 0x4ca0b4, 0x7e830417a0b5, 0x7c83d41ca0b5, 0x7e83d41ca0b5, 0x7e83e41ea0b5, 0x3ec0fe07b83981ac0b6, 0x7f830417e0b7, 0x4921c008003041780b8, 0x8843f010007c83c81d40e806c02fc17a0b8, 0xd7a87e02000f907403601aa0b8, 0x7e02000f907a03a01ae0b8, 0x7e02000f907b03d01d00b8, 0x8842000fd07a03b01b80bc, 0x3f41ba0bd, 0x3f41ea0bd, 0x3fc1ee0bf, 0x1b6708083c81e20c1, 0x6a83341920c5, 0x72835419a0c5, 0x7a83641aa0c5, 0x3bc1ce0c7, 0x3c41a20c9, 0x7083641aa0c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7883b41ca0cd, 0xa803e010007e83c41d00cd, 0x6bd44b21c108003c41d00cd, 0x7e83c41da0cd, 0x3c41c20d1, 0x7c83641ae0d5, 0x7c83841b20d5, 0x7c83841b20d7, 0x7f83841be0d7, 0x6bd41cc0e4, 0x1ce0e5, 0x7e83c41da0e5, 0x3d41da0e5, 0x22107e03c41de0e7, 0x35ea0eb, 0x1b6708083e41e40f1, 0xdb383f81f80f2, 0x35ea0f3, 0x6bd41fc0fc, 0x1fe0fd, 0x37ae129, 0x37ae12d, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae179, 0x4421a5, 0x4401a9, 0x4441a9, 0x4521a9, 0x4621a9, 0x4421ab, 0x4421ad, 0x43a1af, 0x4421b3, 0x4621b3, 0x4421b5, 0x4621b5, 0x4421bd, 0x4501c1, 0x4621c1, 0x4401c9, 0x4441c9, 0x45a1c9, 0x4421cd, 0x43a1cf, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x4501f9, 0x9704b0248, 0x542259, 0x33cd9bb, 0x6bd75399bb, 0x37259bb, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x36cdaf5, 0x3781af5, 0x7e038010007f83e41d00d506082e0140040, 0x6082dc152086, 0x67a435c0be055029811c02e, 0xd7a87e02000f907403601700b5, 0x6bd73760a8, 0x1af5cdd89601e2041, 0xd7aea774821480788344052005, 0x1af5d1f87c01e20e8070834015a070, 0x1ac70e403c41d00c904381e40c2059, 0xd7aeb243900f1074034019208804381e40ea066, 0x6bd7593ac7d2087201d00d005481e40c2059, 0x1af5cdd83c415a041, 0x6bd73762a005c82b0082029, 0x35eb9bb07883000f2041, 0x6c2f5eba4112e03e41e20b805481e00e0059, 0x35eb9bb0788300100041, 0x6f5f593a4112e03e41c20d9060018005a005]
def ts : List Step := [⟨0x35eb9bb12e04001f20e807083401800b804381c00c002d,21,0xfa015e03380ce000501d603a00c10189030e02100aa018a031006000c301840084042c0218085⟩, ⟨0x35eb9bb0788360180041,61,0xa10064050c0a6003001960324060017701be020c0be003a031e0194023012700e002d007e80fe008002bc0ac015a030406240c38084030006180c2011600ae06740a380960130066c0a9018a008206640c2818302fe05500cc004e00c4010808580430240065c06b817e032204780c80085⟩, ⟨0x1af5cdd83c4180041,68,0x170016801280260008009c0ba804601a201c00540081016800b4015805c005c03f405480aa013a06700800149029405000cf019d00ae051c04b0098033606680a900410332055c0ad8182030a060c0bf8189030e02100aa018a01b206200c00186030804780c8006c01ae048003100420216010c0cc0197009c05f80c88085⟩, ⟨0x6bd73760f907883841b2041,67,0x4940370128025604540b4816701b005d00ba80f10038034404e0035017c02e003780a8005000340148081003400b400e802b00b802a4055009d029205280a0015b030403640c40180023c018809b81540314002800280e3033e066806e0198009c04800cb80d702fc06440c801860308010808580430312061c0420085⟩, ⟨0x6bd7593a4112e08842900f106682d415206102c0124052005,6,0x8c00a90172006401100d9⟩, ⟨0x1af5cdd87c41f20f106c833416a041,48,0x298029408e00a601e600f001e80aa027e02000d0815b02ba06080c40180023c045804c800501c6067c0cd00dc03300138090019701ae05f80c88190030c0610021010b008606240c38084013000fc05a81a002ea05c00bc0085⟩, ⟨0x37afac9d2083e41c00d904001c80c205802680a4040008,11,0xb002e005b015402740a4013e015200ec0ad815d⟩, ⟨0x1b6715007c02580f907903c41d00d0066830415207202080b4052005,6,0xd80d80182051002f8137⟩, ⟨0x8c44420ec06803341820bd04e822010e04c,5,0x9e01d403ec08280f7⟩, ⟨0x35eb9bb07c83c41b2041,75,0x3c00c7007500d600e006e80de01d2040407601a50212021c017803900ca014408f806f02cc05ac0b201a202f205d00ba81a4028a02040d1803f013002d40d0015802b403640c4011e00d8026409b81540314039c00501920300056c0c1001100160014071819f00c4066806e0198009c04800cb80d702fc06440c801860308010808580430312061c0420085⟩, ⟨0x35eb9bb07c83c419a041,43,0x4c0054817c003202c00bb809d034803900ac0185030605fc06c818800c404dc0738170019c06980c5011e02a8064800280e3033e06600cb8190009c06180c200420216010c0c0015b0304035c0bf0191⟩, ⟨0x37afaf5d64e8544901f808003e41d00d805c0134010005,5,0x9015201bc098018f⟩, ⟨0x1af5cdd83e41e2041,54,0x2c809d0148007c07a814c0172034c06c001b0182017c0bb817c035002840d381a6033403700ac0189030e021006c8188023c035c0900062013404dc0aa018a0014064800280e3033e06600cb817e032001380c881860308010808580430300056c0c10085⟩, ⟨0xdebebd753b9e90f803c41d00d006082b00e004d0208090010005,20,0xd4001c09180a40298034c06c003e0036004006080d501a8056006c806c00c404dc0aa018a⟩, ⟨0x6bd748214806401a009a005,3,0x84056809d⟩, ⟨0x1af50e403c41b00d006482a414a087,5,0x1140298046c07b011e⟩, ⟨0x6f5f5eba9dcf483c41a00c105c02b015207903801a009a04101c009c048008,27,0x654025007b00f802b80d601ab01f0058c0b8017902f006a80ad815e031006180c2011e022c001407380e3012e03640c5004b⟩, ⟨0xdebebd759210007883a01a00cd05602000f20700340160070030016809c048005,21,0xd0028c050804300d80152004005e0078017602e006d004a00f601f00ac015e02a8062806c8120⟩, ⟨0xd7ae6ec1e2041,54,0xa8014c0288034806a817602dc03d007200ad015c06b804081ad0028017404b805801b606a400881920014039c00280e3026e067c0cc0062032e035c027017e032201b00ab815b030405440aa00d9017e06280c40180030c0610021010b008604780c80085⟩, ⟨0x6bd454010007883a01b00d00668324110087,13,0x1500298051006900d502ec05b807a00e402a205500c500d7⟩, ⟨0x1af50f804001fe0f10680334152070,5,0x14c019203480c5011e⟩, ⟨0x6bd73760ff078836019a08703c81a0052005,38,0x53809b00b602e0015002302e402c00ba01b1030a060c0bf818801ae002804e80ad0360039c0c9018002b606080bf0060026e02500d78154031404780c80186030801080858043⟩, ⟨0x35eb9bb078836019a08703c81a0052005,43,0x1bc08c0072015202e005c8019004602c00ba814402a603800d9015e030a060c0bf818b01b2062004e80ad0360039c0c9018002b606080bf0060026e02500d78154031404780c80186030801080858043⟩, ⟨0x1b93d7a87c43800f907883a01b00c105c021c0f0040,11,0x4bc046808e01dc05f00bb817502a204dc0aa018a⟩, ⟨0xd7a8a803e0100078834019a0a9,5,0x1550362051008f00d7⟩, ⟨0xd7ae6ec1e20d8066821c052005,34,0xda011a008206cc02e009d036006040c2818302fe03640738145023c06d40c901860308010808580430300056c0c1017e00c004dc04a01af02a806280c80085⟩, ⟨0x19e911087e03ec1c00d404a02000fd07c83a01820bf05e82c01520a004381a0080029,22,0xa68112025803e0083005000c803b0098813200de01880900104026a04a004801560308039c0af811a⟩, ⟨0x1af511888843f01c008003f01f20e806803341820bf05e82e014008804381e0098040,13,0x126029e0694081813201d804d80c6008c02aa05500c5017a⟩, ⟨0xd7ae6ec1e208703c0130052005,60,0x29a02e409600ba020c006007601310264018809001b7020804d4048015603700218046808e023401040c0815702b006140c1817f022c039c0a2811e02ea05ec0ba016302f205f00770177036a02040c901860308010808580430300056c0c1017e00c004dc0aa018a032002500d78085⟩, ⟨0x35eba15110878038017808003f41a00c105f82e014008703c8160080029,13,0xb3016a042002980ec00de048008201340250024006f0092⟩, ⟨0x1bd7d7ae7a44502210f007002000d006082e010e07902c0100052005,24,0x2801880240055020401a803a80ec024404b4083815503740248047015702bc03b802e8186030802fc0c500d9⟩, ⟨0x35eb9bb0f004001f80d005a02800f205801c00dc052005,34,0x54800e0162052c0410034016e038802b007b00e8038406c015502bc06080c3808402a806200c000dc00ba061805f818a01b2004803781840084042c0218085⟩, ⟨0x6bd73760f10438130052005,55,0x4e4054810e017201c406d005400f403740a300de037801d40378119022e017803f01bb00ba06e405701b601dc05cc0bb017702f005d40da81450102057806c80bf0310047809b8094035e05500c5017e00c006400c901860308010808580430300056c0c10085⟩, ⟨0xdb384001fa0f107403941aa0d006482a4148070,4,0x21e05d40a700c8⟩, ⟨0x1bd7d7a899049010007e83c41aa0d006482a414807903801a009a04001c00dc06a005,16,0x11402dc031807d00ce01cc00f80b9037c01dc06e80de02bc062808f00dc⟩, ⟨0xdeb81f40f206502680a4048005,3,0x11000f80a2⟩, ⟨0x37afaf5d64e8541e20d006082e41520790268100052005,38,0x56007900fa005403b00490170070003a00d8037e02a4009000901fa01d4037812701fe046408b805e00fc055c0af013702a8035c0bf0060001406ac02e80bf031403640c3015b⟩, ⟨0x37afaf5cf484001e20e506a83401920a904381e40e806701c00dc052005,21,0xe501c4031803e806200ec00580ab815e023c035c0bf006001ce037002e8186030802fc0c500d9⟩, ⟨0x6a42000ff07883a01a00c105c021c0e0040,4,0x1dc022c0b10161⟩, ⟨0xdebebd75939e908003c41a00b8054821c0fa07902680d4052005,32,0xd000c00330062018603c003a81c2015202e005c8008038001d0009005202b0047806b817e00c00028073800c0356017405f818a01b206180c2015b⟩, ⟨0x37afaf505a82a414a07d03c8134052005,4,0x17207000888047⟩, ⟨0x6f5f5ebac9cf483f01e20d006082a410e0790268100052005,39,0x1fc077016c00c403100a6001400aa03c8078804b00ea03e007781c500de07100e180d802aa055c08f0116026e055006b817e00c0039c0d5805d017e062806c818602b607040c20085⟩, ⟨0x1b6707e83c81e20e506803041700b5054821c0e0040,12,0x12203b80b6813302ee05e40ba812a029c032009b8128⟩, ⟨0x1af5d0a83f41e20d006483041700a904381c0080034,19,0x2540850120025c023c06100f1018a05300e3812800de01c00c3011e026e05500c500e7⟩, ⟨0x1bd7d7ae7a42000f107403901aa0d0044021c0f2070034013406a005,11,0x188065006701cc007c0a600b9035606180c2015b⟩, ⟨0x6bd73760f104381e4052005,49,0x194037602d40b6817302e003940bb817902f005d406401c90152002000901c8038c07040d5805d030e021006c80bf0310047809b8094035e05500c500d702fc01800050192030c0610021010b008606000ad818201ce06400de8085⟩, ⟨0xd7ae90429010007c83941aa0d005c022009a005,6,0x1000ad013a02e007c80bd⟩, ⟨0x6bd74821480640134052005,4,0xb806ac04e80d9⟩, ⟨0x6bd748214808003e41e20d506803241700a904401c009a005,4,0x18e04f80a601cb⟩, ⟨0x37ae05502680d4052005,3,0x20009000a⟩, ⟨0x6bd42980ff07c83c41c80d0066032416a07d038013408800c,6,0xa000b5019a00c40a600b9⟩, ⟨0x35eb9bb078821c052005,62,0x7e00ed01880434036808c01e404940b5016802da043007780cf022604a40e781c301b005540e4006f00e000780e700a9039a073008d00410394003005181bd01ce05700c2818302fe03640c4011e022c04dc04a01af02a8062806b817e00c006400c901860308010808580430300056c0c10085⟩, ⟨0x67a43580f106682f014802c,2,0x308062⟩, ⟨0x6f5f5eb9e912406b01e20cd05a02900f205501c00dc052005,15,0x2e0003001700160744043003300e200380ab8159001400480378184⟩, ⟨0x35ea1c807c03a01aa0d00668324152086,7,0x388055813d015c046c09c010b⟩, ⟨0x1af5cdd83c4052005,59,0x4e8099809f0112051809001bc011402c80a0810a016e038805580ad03a602a40e9017302e005c40b2817802ea06d404081c101fa049c06d807501fe045c08d005e00fc063407181d00324056c0c10188030006180c200420216010c08f0137012806bc0aa018a02fc01800c80085⟩, ⟨0x9401a007003501680a404c008,3,0x9c023004f⟩, ⟨0x1af5cdd89701e2029,54,0x3101d5032600900bb000402de05b80cb00ab016c051c045009302ae06080c38084030a060c0bf81880300047806b817e00c001f803a818d024e01bc08b80fd005c03fc02e80db0234038c00281d4032002500d78186030801080858043017e062806c8085⟩, ⟨0xd7ae6ec1e2029,53,0x3701c402d401b00cc0000048c0010003000202f805c006a0048012402401d500c6075802e802e00de036c03a80ff022e046803f018d01c600140ea00d702fc01800ab815e030405440aa00d9017e06280c301840084042c021811e022c064004a01af⟩, ⟨0x35eba4112e88802000f105482980b2028,17,0x13b029804900880069009804f008e80ad015c047808b0063024005800b70175⟩, ⟨0xd7ae90747e25d11004001f00f1054829810c028,13,0x193028e035807100ab03b005d408580d9023c036c0c50120⟩, ⟨0x1b67cdd82d010c08103c81a00ca05801c00d4048005,12,0x1e011401a008300f401cc0af01820312061c0420085⟩, ⟨0x1af5cdd83c414c08604081a00b0005,58,0x5480a000e206ac03c804d00ec048404400b8017207680ad815e030406200c0007e00ea06340b881d9026e05500c3001300c601bc08b81840084042c02180b702c605e40c980d601b6062806c8147024005f407e80ff009c075c071011a01c602500d7811e032006140c1817f⟩]
def os : List (Nat × Nat) := [(413,0x35eb9bb12e04001f20e807083401800b804381c00c002d), (414,0x35eb9bb0788360180041), (415,0x1af5cdd83c4180041), (416,0x6bd73760f907883841b2041), (417,0x6bd7593a4112e08842900f106682d415206102c0124052005), (418,0x1af5cdd87c41f20f106c833416a041), (419,0x37afac9d2083e41c00d904001c80c205802680a4040008), (420,0x1b6715007c02580f907903c41d00d0066830415207202080b4052005), (421,0x8c44420ec06803341820bd04e822010e04c), (422,0x35eb9bb07c83c41b2041), (423,0x35eb9bb07c83c419a041), (424,0x37afaf5d64e8544901f808003e41d00d805c0134010005), (425,0x1af5cdd83e41e2041), (426,0xdebebd753b9e90f803c41d00d006082b00e004d0208090010005), (427,0x6bd748214806401a009a005), (428,0x1af50e403c41b00d006482a414a087), (429,0x6f5f5eba9dcf483c41a00c105c02b015207903801a009a04101c009c048008), (430,0xdebebd759210007883a01a00cd05602000f20700340160070030016809c048005), (431,0xd7ae6ec1e2041), (432,0x6bd454010007883a01b00d00668324110087), (433,0x1af50f804001fe0f10680334152070), (434,0x6bd73760ff078836019a08703c81a0052005), (435,0x35eb9bb078836019a08703c81a0052005), (436,0x1b93d7a87c43800f907883a01b00c105c021c0f0040), (437,0xd7a8a803e0100078834019a0a9), (438,0xd7ae6ec1e20d8066821c052005), (439,0x19e911087e03ec1c00d404a02000fd07c83a01820bf05e82c01520a004381a0080029), (440,0x1af511888843f01c008003f01f20e806803341820bf05e82e014008804381e0098040), (441,0xd7ae6ec1e208703c0130052005), (442,0x35eba15110878038017808003f41a00c105f82e014008703c8160080029), (443,0x1bd7d7ae7a44502210f007002000d006082e010e07902c0100052005), (444,0x35eb9bb0f004001f80d005a02800f205801c00dc052005), (445,0x6bd73760f10438130052005), (446,0xdb384001fa0f107403941aa0d006482a4148070), (447,0x1bd7d7a899049010007e83c41aa0d006482a414807903801a009a04001c00dc06a005), (448,0xdeb81f40f206502680a4048005), (449,0x37afaf5d64e8541e20d006082e41520790268100052005), (450,0x37afaf5cf484001e20e506a83401920a904381e40e806701c00dc052005), (451,0x6a42000ff07883a01a00c105c021c0e0040), (452,0xdebebd75939e908003c41a00b8054821c0fa07902680d4052005), (453,0x37afaf505a82a414a07d03c8134052005), (454,0x6f5f5ebac9cf483f01e20d006082a410e0790268100052005), (455,0x1b6707e83c81e20e506803041700b5054821c0e0040), (456,0x1af5d0a83f41e20d006483041700a904381c0080034), (457,0x1bd7d7ae7a42000f107403901aa0d0044021c0f2070034013406a005), (458,0x6bd73760f104381e4052005), (459,0xd7ae90429010007c83941aa0d005c022009a005), (460,0x6bd74821480640134052005), (461,0x6bd748214808003e41e20d506803241700a904401c009a005), (462,0x37ae05502680d4052005), (463,0x6bd42980ff07c83c41c80d0066032416a07d038013408800c), (464,0x35eb9bb078821c052005), (465,0x67a43580f106682f014802c), (466,0x6f5f5eb9e912406b01e20cd05a02900f205501c00dc052005), (467,0x35ea1c807c03a01aa0d00668324152086), (468,0x1af5cdd83c4052005), (469,0x9401a007003501680a404c008), (470,0x1af5cdd89701e2029), (471,0xd7ae6ec1e2029), (472,0x35eba4112e88802000f105482980b2028), (473,0xd7ae90747e25d11004001f00f1054829810c028), (474,0x1b67cdd82d010c08103c81a00ca05801c00d4048005), (475,0x1af5cdd83c414c08604081a00b0005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 413 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x30c9858bf25e82f29720b885c025b0ec46ec3331988a7050226d13488583e01ed0f587843b21d20d384a023611a05f02f016e0b605882c015c0a60520284140096049824811e08b042820810207d03601ac0c005702a812008a03d01d80b803c009004001800a004 else (if page<2 then 0x5262909436a14509a849422a094f827b93b49be4dda6dd36a9a24cfa5d52cc92547f23c514687f42b214d0a484d420a0f106c7f63fa9fb8fb07b13d49e88f3e7823c09dc0eda76a3b41d90ec675739d1ce0e5c72c3769bacd9a6c935a9a5cd1e679339997cc9a631 else 0x7c83d15e6ef30796bc99e40f1176c3b35d46e95742ba05cfce49719b7f9bfadee6f23745b76d2568233e59eacf466fb31595eca464d32417e8bdc5e42e3570ab7e5b6ad69676b36595ac79638b155882be15dcaec5742b915c6ae0565aad9544a9e54a29a54c6a5c)) else (if page<5 then (if page<4 then 0x9a1ccda64f2c691bc8423bd1ce8dcc69233f19c8ca460a2fd17b8bbc5ce2d11678a2450a27512188ec466231117874c2da1630b085742ae14d09c84cc1ca0d505c82d40e604702180d404a023004801c009ffeffa7fa3f8dfb6fda7eb3f4df86fc17dfbef9f32f97 else 0xad9d6c6b615aead0561ab01574aafd536a8553fa9cd4a6a37516a87d436a0b4faa7c53de9ed4f1a7253869b74cfa64530e9694a1a4d525a905480a3fd1e28e346da35519a873430a16d09283f41ca09503680f4029ff4efe75b3a29d04e727073829c04dfa6d9363) else (if page<6 then 0xc2ee14f097842c1ce0d3065831c1860bf05d82dc0cdfb6fd17dfbeedf72f9d7ccbdfded6f637afbd5de92f3f799bcbde56f29793bc45dbee85710b81dbc2da16bcb57da26d0d67fb3cd9d6cd5649b1f58f6c71635b04581abf95f9af55762baf5d6ae9d742b9f5b4 else 0x1ad6d6aeb4f5a1accd636ad3559aaad53ea6f531a6dd24e7a33c59cfc37e1bb0d5869c3461970c9863c3161830bf85e))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6264 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6264 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6264 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6264 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6264 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6264 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 12, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6264 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 396) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6264 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6264) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.u60Bank73195) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg396 : ∀ k : Fin 3, 6588 ≤ seedRef (396+k.val) ∧ seedRef (396+k.val) < 6665 ∧ seedMask (396+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (396+k.val)-6588) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 396 ≤ i) (hi : i < 399) : 6588 ≤ seedRef (i) ∧ seedRef (i) < 6665 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-6588) := by
  have h := origin7Pg396 ⟨i-396,by omega⟩
  rw [show 396+(i-396)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6588 ≤ i) (hi : i < 6665) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh7) (i-6588) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 6588+(i-6588)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt7 (i-6588) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg399 : ∀ k : Fin 2, 6717 ≤ seedRef (399+k.val) ∧ seedRef (399+k.val) < 6768 ∧ seedMask (399+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (399+k.val)-6717) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 399 ≤ i) (hi : i < 401) : 6717 ≤ seedRef (i) ∧ seedRef (i) < 6768 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (seedRef (i)-6717) := by
  have h := origin9Pg399 ⟨i-399,by omega⟩
  rw [show 399+(i-399)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6717 ≤ i) (hi : i < 6768) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh9) (i-6717) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 6717+(i-6717)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt9 (i-6717) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg401 : ∀ k : Fin 2, 6768 ≤ seedRef (401+k.val) ∧ seedRef (401+k.val) < 6814 ∧ seedMask (401+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (401+k.val)-6768) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 401 ≤ i) (hi : i < 403) : 6768 ≤ seedRef (i) ∧ seedRef (i) < 6814 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (seedRef (i)-6768) := by
  have h := origin10Pg401 ⟨i-401,by omega⟩
  rw [show 401+(i-401)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6768 ≤ i) (hi : i < 6814) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh10) (i-6768) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Inherited11 i (by omega)]
  simpa only [show 6768+(i-6768)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt10 (i-6768) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg403 : ∀ k : Fin 10, 6814 ≤ seedRef (403+k.val) ∧ seedRef (403+k.val) < 6871 ∧ seedMask (403+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (403+k.val)-6814) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 403 ≤ i) (hi : i < 413) : 6814 ≤ seedRef (i) ∧ seedRef (i) < 6871 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (seedRef (i)-6814) := by
  have h := origin11Pg403 ⟨i-403,by omega⟩
  rw [show 403+(i-403)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 6814 ≤ i) (hi : i < 6871) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh11) (i-6814) := by
  simpa only [show 6814+(i-6814)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25FreshAt11 (i-6814) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6871, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs399 : i < 399
  · by_cases hs396 : i < 396
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin7Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
  · by_cases hs401 : i < 401
    · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin9Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs403 : i < 403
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
theorem osLen : os.length = 63 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 63, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<63) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<63) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.u25State12]
  by_cases h : i<6871
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6871 < 63 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6871) hj
    change Sat f (wantedMask (i-6871))
    rw [q]
    exact outGood f good _ hj
