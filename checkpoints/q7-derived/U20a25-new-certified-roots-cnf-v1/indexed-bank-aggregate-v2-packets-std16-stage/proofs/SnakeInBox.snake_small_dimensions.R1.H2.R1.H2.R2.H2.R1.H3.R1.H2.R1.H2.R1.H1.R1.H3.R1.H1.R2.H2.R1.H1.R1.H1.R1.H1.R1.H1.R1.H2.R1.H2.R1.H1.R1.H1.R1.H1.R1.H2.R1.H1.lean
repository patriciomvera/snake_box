import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x28806402a013008a004, 0x148044012005, 0x11401a005, 0xa404a005, 0x2a812408a005, 0x32812408a005, 0x37ae07d0388194092005, 0xdeb821808c02600b0038010007, 0x148044012007, 0x248044012007, 0xf804401e007, 0x9c01e007, 0x11c01e007, 0x8c00e006e02000c8050022007, 0x2b80dc02e007, 0x11c02e007, 0x1b80a404e007, 0x3380a404e007, 0x3380dc04e007, 0x11c04e007, 0x27812408e007, 0x2b812408e007, 0x33812408e007, 0x4400a00300088038018008, 0x8801c40920410100044018008, 0x880140082029010004401c008, 0x4400a0030010004401c008, 0x4600b0038010006402c008, 0x4a00d003801800a4048008, 0x4a00d003801800a404c008, 0x5200d00500248118088008, 0x5200d00580248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x2480a4022009, 0x2c812408a009, 0x1a00b, 0x1e00b, 0x5a00b, 0x5e00b, 0x7600b, 0xd600b, 0x11a00d, 0x11e00f, 0x208084032011, 0x20808403a011, 0x20808403e011, 0x308104042011, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x388104062011, 0x1a400540104062011, 0x308144092011, 0x388144092011, 0x3881840a2011, 0x122011, 0x126013, 0x74032015, 0x9b01d807c03801b80c804c016, 0x1640ae017, 0x334419806c02fc126018, 0x6688130018, 0x104072019, 0x2c8154092019, 0x2c815c092019, 0x308164092019, 0x3c8164092019, 0x3c81640aa019, 0x3c81640ae019, 0x132019, 0x334410006082f81700b0050027c13409604a024010c01c, 0xcd106701780a004d025011801c, 0x668813801c, 0x674013c01e, 0x14003f81c408203c01c00dc060020, 0x37561f807c83601700b704081c408203c01c00dc060020, 0x608204082021, 0x142021, 0x194052025, 0x6f5c0ec06e034019c08c026, 0x3380dc052027, 0x19c08e027, 0x1bc0ce027, 0x99c0ee027, 0x34dc0a801d00b8058028, 0x34859d105400b8058028, 0xd376744150028, 0x69b0150028, 0x104072029, 0x67f015802c, 0xd2067f415c02e, 0xda86c8c2f017004001fc0f2071028010406e030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x608104072031, 0x608204082031, 0xec06e033, 0xea033, 0x4ce036, 0x104072037, 0x3c81dc0ae037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x1b50d9185e00f207603a01c4082038, 0x5e01000790328160092038, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01d00d0038, 0x1e4082039, 0xd37690417403a, 0x60820408203d, 0x17a03d, 0x60820408203f, 0x494040, 0x5e00f207403881a00b0041, 0x4081e40c2041, 0x2f007903b01c40ca041, 0x4081e40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x808304142041, 0x6082fc17a041, 0x288134092045, 0x328154092045, 0x1640aa045, 0x1b40ca045, 0x1d40ca045, 0x33815c092047, 0x1640ae047, 0xd4e69b4190048, 0x6a68190048, 0x3081640aa049, 0x3c81640aa049, 0x36fa0f807901640aa049, 0x3081640ae049, 0x3c81640ae049, 0x3c81840b2049, 0x6b1819c04e, 0x7081840b2051, 0x6c901c009303001680ac054, 0x1b2204981680ac054, 0x35edac706b03500ac054, 0x3c81840b2055, 0xe6055, 0x1e40ea055, 0x3c81840b2057, 0x1dc0b2057, 0x5e0100079034019c0c2057, 0xe6057, 0x2f008003c81d80d0058, 0x1b2059, 0x3645af307003680c005a, 0xd926bdc1b405a, 0x1b2407002180e6060, 0x1b24d638380126060, 0x998494060, 0x7903a81cc0e403901a80cc064, 0x20503901a80cc064, 0x36a5b2307303900cc064, 0xda76c840cc064, 0xda86c8c0cc064, 0xda76c841c8064, 0xda86c8c1c8064, 0xd6065, 0xe6065, 0x1e40ea065, 0x1ca065, 0xda76c841cc066, 0xda86c8c1cc066, 0x3f81c40de067, 0x1dc0de067, 0xe6067, 0x1ce067, 0x1d2069, 0x36460f007501c80e006a, 0x36f9b4d07803a80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x69bb3a206b, 0x34d806b, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdbf6d441e0070, 0x6d4c1e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0xea073, 0xee073, 0xd926b1c126073, 0x6d4b64a073, 0x1f40f2075, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0x6dfc1f0078, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x3100c80540240112086, 0x126087, 0x3300b80500264126088, 0x6601b00b804c8258128088, 0x7482a414a089, 0x7482a414e089, 0x7482c4152089, 0x748324152089, 0x12608b, 0x67817c0a004f826812c08e, 0x1b00bc05c02c414009d04d026412c090, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x19806c02f4132093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x6c93592093, 0x35e4093, 0x3640093, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8b01e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x6781bc0be050027c134096, 0xdb03d817c0b805b82c814c096, 0x7e036c10007c83d81b00be05c02dc14c096, 0x708304142099, 0xce80384142099, 0x304172099, 0x7c83841b2099, 0x49609a, 0x70830414209d, 0x30417a09d, 0x6082fc16e09f, 0x70837c19e09f, 0xe004001820be05e02e01600a0, 0x7083741a20a1, 0x3a41ca0a5, 0x7382dc1520a7, 0x3a41ce0a7, 0x7883041620a9, 0x3041720a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7883a41ca0a9, 0x7c83a41ca0a9, 0x7883a41ce0a9, 0x7c83a41ce0a9, 0x7c83c41d20a9, 0x1b50d9183e41d20a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x4ce0b6, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01b00b8, 0x1d60bb, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083f41f20c1, 0x3f810007e83e81d80dc, 0x9984940e0, 0x21d07903a81cc0e4, 0x22907903a81cc0e4, 0x22c07903a81cc0e4, 0xda76c841cc0e4, 0xda86c8c1cc0e4, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x7c83c41d20e7, 0x3dc1d20e7, 0x1d60e7, 0x1b50d9183e41e20e9, 0x7c83dc1ea0e9, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3a20eb, 0x34d80eb, 0x3f41f20f5, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae137, 0x37ae141, 0x408145, 0x37ae149, 0x37ae171, 0x37ae179, 0x440189, 0x438199, 0x440199, 0x45a199, 0x462199, 0x45a19d, 0x43a19f, 0x43a1b7, 0x4501b7, 0x4381c1, 0x4621c1, 0x4521f1, 0x4501f9, 0x4581f9, 0x4421fd, 0x4601fd, 0x43a1ff, 0x4401ff, 0x4501ff, 0x4601ff, 0x33a19a3, 0x34d99d1, 0x34d9a41, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3699b21, 0x36f9b23, 0x36a1b25, 0x36fdb53, 0x3755b7f, 0x43a0f207883a81d20a9, 0x36460f807501e00e406a, 0x334411804c024c0b003801b8080014008, 0x6eab58e093, 0x6b241d4093, 0xfc076037, 0x1b7ed9183a81cc0e4, 0x5200d0058028012408c005, 0x364a0eb, 0x6d4b6460ea03901a80cc064, 0x21c07083041500a004c824c120086, 0x364bb23, 0x668833017805c024c11008003c81a00ce057, 0xbc01e40e8071034015c082038, 0x34d800b, 0xd3702a00d6028, 0x34dc0ba05702b0150028, 0x4a012606801780a4022004, 0x4a012606801680a4022004, 0x35edac7cd105e01f40ee06482e012608803c81d00e2068, 0x6f5c1d20c90498168022004, 0xbc01e40e206802b8124082037, 0x3f810007e83e41d60c1, 0xdeb899c1f20eb07483841900a904981c40aa011, 0x220050018008002200b, 0x37afaf607583a41900a904981c4022004, 0x6d4b5edac70bc03981c809303c81a00c2049, 0xdebeeaf3a024a08003e81d80e105c02dc16007903401600ae037]
def ts : List Step := [⟨0x1bd7d7b6b1f3a00fa07883b81d80e105c02dc16009303c81a00b0037,33,0xf80210045c07b8142028a05040a481480294044408581100198032c064007b00f401b00368094012205cc06f80e0026c056c03780740226044807900dd⟩, ⟨0xdeb83ac1d20a90498168022004,46,0x488088011605d00848065013c027c0b900bf020803f005e817102ac04ac060811d02a802140a800c401c605480a8809c01c8053c0b0012c025404a409401230240037c07080e001c404d8058816c01fa044807900dd⟩, ⟨0x3757b7ed9185e01d40e9070832015209303c81640ae038,36,0x1d0044007c80cb014c0318063807702ca02f00ac01390270036c0778040016e052c05d014c010a011c04580d901bc038803a00b101fa044807900dd02a4057004d0096⟩, ⟨0x36fdb2307c83a81d20a9,3,0x5780808103⟩, ⟨0x6bdb58e2670bc03a81d20e106402a4126059,50,0x76010b01f60330056006900d0032003500bc02b004f809c00db01de010005b814b0174053004280460128022404881760134037c07000da01bc03f4089015202b80424033006500e803c806e815b017e05dc06080e20188058c0aa00e3⟩, ⟨0x1af6d6385e012607903881a00b0037,11,0x2440338094013201d403c00df01c001d007900dd⟩, ⟨0x1ac70bc03a81d20c8054824c0c005a,22,0xaf0100020402f00bc8178017e05dc060809e018802700b1815401c6038407100b100ca027c07900dd⟩, ⟨0x36fdb2307883a81d20a9,3,0x5780800102⟩, ⟨0x6c8c2f00ea03c81c40d406802c0124082037,9,0x16100d00308035809900ea019805c0078⟩, ⟨0x1babda86c8c4580e905c024c0f2075,13,0xe901f2044005300cb0152031806380d901bc044807900dd⟩, ⟨0x37afb7ed91e7401d40e9054824c0f206a0300168092011,45,0xfa015803b003400c800d405f409f013a0270036c0778040011e042c0228088013403300be005e007005b403c0035017805ec09300da01bc04d409b00b101fa0448084806600ca027c03a00f201ba052c0aa80b7⟩, ⟨0x364409303c81680b2049,3,0x240044008b⟩, ⟨0xdbf08741ec0ea07482f816e0a904981c00d4066,14,0x7600fb015602d00ac013e01b4037807100e601fa044807900dd⟩, ⟨0xdd5edf82000f607503a416e0a9050026412607e03e01c00d4066,14,0x6a00f701a0050009c01800216044006600cb01fa044807900dd⟩, ⟨0x1bd7dbf6df73a00ea074838416e0a904981e40e806a02c00dc014008,24,0x1800604077815a00d00320061807b00f4013c066806c00da01d40710112025e04d8058806600e803c806e814b⟩, ⟨0x6f5f6fdb7d07482a41260790300168022004,49,0xa102660050001003d00fc01cc01180210132004000b8067012002a404a0064018406080bf809b02fc03840728112026204d0058810900cc019404f807401e403740a600ba001600000b3014f01ac00ec043015102f405d409b016c⟩, ⟨0xdbfe7402f00ea07482a412607903501800b4049,44,0x28003dc085815801f8044007780cc016a032c020007b00f001e8066804500dc01b00520090013a031406180c2015e02a004c00930182055c06780e2016203f4089010900cc019404f807401e403740a580b8⟩, ⟨0x6df02f00ea07482a412607903a01a80b0037,14,0x55810200d002cc036007502a60398058806600e803c806e80b6⟩, ⟨0x1bd707482a41260790300168022004,30,0x59810002da029404800a90128061405b017f030605f80c2015301cc01d00588065013e03c806e8086029802e80a7815102f405d40b60136⟩, ⟨0x1b4ed9083c41d20a9,3,0x4700800102⟩, ⟨0xdbe05201d40e9054824c0d405a02c0124022007,15,0x1fc05180900030005c0110023007002ec0c380b602a80398058800b⟩, ⟨0xda8024c0e605a,6,0x520090015e02a004c0093⟩, ⟨0xdebed3b3a02210cf03a41700a0049819008c03700b0044010007,21,0x4c01ae01f4006002d01d0002408f80f90028029405180cf01b2036806f00e600e8044807900dd⟩, ⟨0x1bd7dd5ed3b3a00ea07483841700b704981c40b205702480dc022007,38,0x8580cc01d801e409100fb00be046c04080aa031404f809e813a027204e006d80ef008000800218084007c036806f00e2022404d009a80b10296002c04d003500e803c806e8038⟩, ⟨0x1bd7d6303e01d40e9054824c0f006002d0124022007,55,0x3ac07a80f6027a013009c003001b6023400e00ef002c0038020002000840200048018b007000d405d809a030e026c0c400b602b202fc0c480b70192032807080da01c403980728074025c04d005880fd02240194084809f01e4037405d014b0298053c0a8800b⟩, ⟨0xcd108703f01b60cc03e41d20d805b82a4132093,19,0x49407680e701a6034803e003f01a2036c06e004801b2036806f007401fa044807900dd⟩, ⟨0x6f5f3440f907503a415209303501800b405902b0124022007,41,0x2c0094006807980f4016a023c025810502c600f0048000f008400b8020018d01340364089012e025e04240330065013e01d007900dd0016041008c813a0278046c09f8143023404040710103⟩, ⟨0x19a208c026012605801b8044014008,7,0xb80ad004000cc01d007900dd⟩, ⟨0x7c83a81d20e0054824c0c005a,9,0xc1013a05dc0b1809b019e038407100e5⟩, ⟨0xcd108703f01b60cc03e41d20e105b82a4132093,2,0x78818d⟩, ⟨0xdeb83a41520930300168022004,38,0xc70043031e01000c88190028604fc09d01190234046c08081030318061800580000296059805d014c010c053c0a8817a0212019404f803b01ac038807900dd025e04d80b60175⟩, ⟨0x37ae06803081400920410100064010007,7,0x44011801d008801040978134⟩, ⟨0xbc03a81d20a904982000f207002d01600ac038,10,0x5e017b0120030404a00c300da026407100b1⟩, ⟨0x36fdb2307503a4152070,2,0x5e017b⟩, ⟨0x7c03a81d20a904981e00e006602d0158092045,14,0x5b00ba014602fc0a7807f0126054404800e3032a032807100e6⟩, ⟨0x36440ea073039012606602d0158092045,9,0xba0140053c03f809302a2024007180e2⟩, ⟨0x3a81d20a904981e00e006602d0158092045,10,0x5380b5014404140cb80be020204100818196⟩, ⟨0xdeb83a81d20a904981680b00500248080022007,20,0x3300650030803500c4007000c000e002e00880118074022403c806e812e026804d8058800b⟩, ⟨0x1b52d9183a81d20a903c01a80cc064,6,0x5101010206032805b80a4⟩, ⟨0xd9183c81d40e905481e00e406a,3,0x5dc0ac80c1⟩, ⟨0x1bd707503a415209303081680b2049,20,0x33402bc054019b0174053c0a88091024e0270093016301200228043808c01be038407000e2⟩, ⟨0xdeb83a415209302d0124022004,22,0x6080c4032a058c0718151006a053c0b80166000206640ce003701c404b80ba8031032401d007900dd⟩, ⟨0x6c8c2f00ea04001e40e406f03501a00b0038,6,0xb080a9015c01b404c80b8⟩, ⟨0x6f5c1d20a90498168022004,36,0x1220254049019e00c000e401a807600de06540cd80c1018802700b180e3017405440428086033a06480a9015c02ea037c07080e001c401d007900dd026a04d8058816c⟩, ⟨0x1bd7d3602a01260680308164022004,22,0x8c008e00ca006c009000d003e002802d8000006c01680b3014d007603580970130006201d007900dd⟩, ⟨0x6f5f5380c8054024c0d006102d0164022004,13,0x1630138038c048808a010e0544042814f0340037c07080e0⟩, ⟨0xdebe9b82000d805b82a012606802801240880380180060022007,30,0x6c00f40092012c02000f50296013002c802f0060014000f801c002a0038010000b019e036406d0074025c04c009a003a0214044807900dd⟩, ⟨0xdebe9b82000d805b82a012606802801240880380180060022004,11,0x9000c8057004e00980148028005400040d1012e⟩, ⟨0x36fdb23d3703e41d40e90540104062011,6,0x5b812402ce02f00190035⟩, ⟨0x6f5f6fdb2307503a41c20b7054024c0b205502480e0022004,22,0xaf0121023c02f001c01a30348045002100800112038803a011201e40374058815002a4057004d0154⟩, ⟨0x36fdb2307c83c41d40e9,3,0x578090811e⟩, ⟨0x6eaf3a014007c83d01c20d805b829012607101b80c0030011,25,0x4d019800bc086004b021a03d0039014401d004e809c80db01de01000a580d901bc019803a010a0228044807900dd⟩, ⟨0x1bd7dd5ec8c1f20ea07483941c20d805b82a012607201b8060022008,25,0x5302c2007c05c8059034e047c07c80aa026004c80588066024e06900a8015202b801d007900dd0178069806080e2⟩, ⟨0x1b52d9184a01d409303901a00cc03701800a4010004,11,0xac0b0800100a2004800f001f00cc01d007900dd⟩, ⟨0x1bd7d3683a81d209302d0164022004,65,0x4e0288013c038813a00be036c0778081008005840a5816700b206a4058015e035000940d18038017806980d20114017e010c0458091034a0304062009e0138049c0b1815402b6038c0a88085029e037c07080e001c404c009a81500134019803280740214042404f81a102a405700cf816c0162044807900dd⟩, ⟨0xdeb83a81d209302d0164022004,24,0x24007c0050000006c01680b3014d03540198032809f034200ec06b007401e4037409800b102d8067c0a9015c⟩, ⟨0x2500ea04981a007003701800a4010004,15,0x3100b0816301c605440a780b802cc00ac000805100a6004800f001f⟩, ⟨0x4a01d40c804981a007003701800a4022004,8,0x2cc0004042800a004806b00a9015c⟩, ⟨0xd3702a005000b,4,0xae00a4014002a⟩, ⟨0x37afb2307503a4126072035016009203801b809c022007,25,0x6c017e0158092009f016400dc01c0082004600840b08015002803c806e8134026c02c405c0154016e0304071000b⟩, ⟨0x1bd703401840b004902080c0022007,8,0x1c00700118037006204b809a000b⟩, ⟨0x8801900a80500264126090,9,0xd0019c04e409b80cf01e0044807900dd⟩, ⟨0x1bd7da86bdb58e0f907503a41c20b7054026412605802480dc022007,23,0x24403f80170044008c0530038035002f007881a601be038009a00b102b60304062016301c603880058048⟩, ⟨0x6eaf6a1b230db03a41700b704981e40ee037,13,0xec021603ec06600ac00d201a006400da01bc044807900dd⟩, ⟨0x37ae0ea074824c0b403801b80c0022004,63,0x40048803d00e60250032009900d806cc05f81b2027c05880778109013c027c0d801af01e0063c0058000035c02dc06080c40138058c0aa015b01c605440a58085029e059c02c805a035a037c06780e101c000ec06b00e200e8044807900dd025e04c00988136016200e80b6019f02a005480ae01ab⟩, ⟨0x36a1af6d6385e012607903401840b0038,13,0x9701480244054809400da01d806f80e000e803c806e80e3⟩, ⟨0x1bd7d4e032015009303401840b005001c00c0022004,17,0xd0038007c005005a010a06c00000170007603580970130006201d007900dd⟩, ⟨0x6b1c2f00ea074824c0e006a03081680b0038,14,0xda80b7017e069805e00c1018802700b1815401c6038407100b1⟩, ⟨0x1bd707503a412605a01c00c0022004,20,0x2a206dc05d0085010c00dc01c81b6013e01940da00f201ba04d8058816c033e05480ae01ab⟩, ⟨0xdeb83a81d209302d00c0022004,22,0xd80000010a027c0d7005a00ca016c03301b80076035803a00f201ba02c40b6019f02a005480ae01ab⟩, ⟨0x6f5c1d40e90498168022004,58,0xd9813e0132058805f80ee034802dc085018f0182042403280c4013c027c0b18154036e056c071800b02a20000042814f029606b80b3814d00b001840190036006800cc01a8062037206ac0a7015002a40570067803b01ac038803a011201e403740978136016200e80b6019f⟩, ⟨0x37ae0e90498168022004,42,0x802a002601c0051005d00a2017000f001f02d405a402d803202ac00900b400c1010a054006200e302a40544072014f02c004b00918120021c041c08301ba033e05b0071007401e4037409800b1⟩, ⟨0x4a00d004101c00a4022005,4,0x3c000c0028032⟩, ⟨0x1bd7da8ec935edac7ce803e81dc0ec07482a41260580248118022005,23,0x2fc0ba010401f8042403280bd013c027c01c003702be04d0058815401c6030406200e201fa044807900dd⟩, ⟨0x6bdb58e0f804981c80b2049,9,0x910116022405f80df01c003880aa00e3⟩, ⟨0x6f5f6a3b24d7b6b1f3a00fa07703b01d20a9049819c0920300138044010005,24,0x340010027802000c000e005e0104037c06f402a005500e8044807900dd025c04d009a80b101c6030406200e2⟩, ⟨0xdebebd81d60e9054824c0ca0590248044010005,47,0x348068804001d404ec0210146012205b80968116022002100658020001000e005e0104037c026806f80e001b2036806f01340162038c0ad80c1018805440a7812c01c4052c095815002a403900b000fd022403c806e8007⟩, ⟨0x6f5f5ec0eb07482a41260650248044010005,39,0x2fc0ba010401f8042403280bd013c027c01c0037004407000038134016204a0094812a02a804740718123024003040620151029e04b0071012b02a00548072016001fa044807900dd⟩, ⟨0x37afb51d926bdb58f9d007d03b81d80e9054824c0ce0580248044010005,29,0xbf02e8041007e010900ca02f404f009f007000dc01100060122020c0de80df01c004d0058815401c6030406200e201fa044807900dd⟩, ⟨0x37ae0f907583a41900a904981640aa011,19,0x5bc04f009f010e03c806e808502a4039005e010401c603040620151029e04b00b000e2⟩, ⟨0x4d80ec03b01c00dc04c016,3,0xf40ae8063⟩, ⟨0x6f5f5ec0eb07483201520930180044010005,58,0x8881470218042c09c00cc01b602b408a00ee02120100029009e013e010c0420096011402440e180bc020806f804d01c2037e02880e0808501be03800588128025204a80ad811d01c6048c0900156018203100a8814f025803880a5812b02a00548072016001fa044807900dd⟩, ⟨0x3649af6d63e6882f00fa07703b01d20e60720324152093,37,0x10f028a045409c809e02c8044004b80a20196024405480c60128031c0b58078017802fc07f00ff01aa037c07000740162056c0aa00e302ac030406200e201fa044807900dd⟩]
def os : List (Nat × Nat) := [(372,0x1bd7d7b6b1f3a00fa07883b81d80e105c02dc16009303c81a00b0037), (373,0xdeb83ac1d20a90498168022004), (374,0x3757b7ed9185e01d40e9070832015209303c81640ae038), (375,0x36fdb2307c83a81d20a9), (376,0x6bdb58e2670bc03a81d20e106402a4126059), (377,0x1af6d6385e012607903881a00b0037), (378,0x1ac70bc03a81d20c8054824c0c005a), (379,0x36fdb2307883a81d20a9), (380,0x6c8c2f00ea03c81c40d406802c0124082037), (381,0x1babda86c8c4580e905c024c0f2075), (382,0x37afb7ed91e7401d40e9054824c0f206a0300168092011), (383,0x364409303c81680b2049), (384,0xdbf08741ec0ea07482f816e0a904981c00d4066), (385,0xdd5edf82000f607503a416e0a9050026412607e03e01c00d4066), (386,0x1bd7dbf6df73a00ea074838416e0a904981e40e806a02c00dc014008), (387,0x6f5f6fdb7d07482a41260790300168022004), (388,0xdbfe7402f00ea07482a412607903501800b4049), (389,0x6df02f00ea07482a412607903a01a80b0037), (390,0x1bd707482a41260790300168022004), (391,0x1b4ed9083c41d20a9), (392,0xdbe05201d40e9054824c0d405a02c0124022007), (393,0xda8024c0e605a), (394,0xdebed3b3a02210cf03a41700a0049819008c03700b0044010007), (395,0x1bd7dd5ed3b3a00ea07483841700b704981c40b205702480dc022007), (396,0x1bd7d6303e01d40e9054824c0f006002d0124022007), (397,0xcd108703f01b60cc03e41d20d805b82a4132093), (398,0x6f5f3440f907503a415209303501800b405902b0124022007), (399,0x19a208c026012605801b8044014008), (400,0x7c83a81d20e0054824c0c005a), (401,0xcd108703f01b60cc03e41d20e105b82a4132093), (402,0xdeb83a41520930300168022004), (403,0x37ae06803081400920410100064010007), (404,0xbc03a81d20a904982000f207002d01600ac038), (405,0x36fdb2307503a4152070), (406,0x7c03a81d20a904981e00e006602d0158092045), (407,0x36440ea073039012606602d0158092045), (408,0x3a81d20a904981e00e006602d0158092045), (409,0xdeb83a81d20a904981680b00500248080022007), (410,0x1b52d9183a81d20a903c01a80cc064), (411,0xd9183c81d40e905481e00e406a), (412,0x1bd707503a415209303081680b2049), (413,0xdeb83a415209302d0124022004), (414,0x6c8c2f00ea04001e40e406f03501a00b0038), (415,0x6f5c1d20a90498168022004), (416,0x1bd7d3602a01260680308164022004), (417,0x6f5f5380c8054024c0d006102d0164022004), (418,0xdebe9b82000d805b82a012606802801240880380180060022007), (419,0xdebe9b82000d805b82a012606802801240880380180060022004), (420,0x36fdb23d3703e41d40e90540104062011), (421,0x6f5f6fdb2307503a41c20b7054024c0b205502480e0022004), (422,0x36fdb2307c83c41d40e9), (423,0x6eaf3a014007c83d01c20d805b829012607101b80c0030011), (424,0x1bd7dd5ec8c1f20ea07483941c20d805b82a012607201b8060022008), (425,0x1b52d9184a01d409303901a00cc03701800a4010004), (426,0x1bd7d3683a81d209302d0164022004), (427,0xdeb83a81d209302d0164022004), (428,0x2500ea04981a007003701800a4010004), (429,0x4a01d40c804981a007003701800a4022004), (430,0xd3702a005000b), (431,0x37afb2307503a4126072035016009203801b809c022007), (432,0x1bd703401840b004902080c0022007), (433,0x8801900a80500264126090), (434,0x1bd7da86bdb58e0f907503a41c20b7054026412605802480dc022007), (435,0x6eaf6a1b230db03a41700b704981e40ee037), (436,0x37ae0ea074824c0b403801b80c0022004), (437,0x36a1af6d6385e012607903401840b0038), (438,0x1bd7d4e032015009303401840b005001c00c0022004), (439,0x6b1c2f00ea074824c0e006a03081680b0038), (440,0x1bd707503a412605a01c00c0022004), (441,0xdeb83a81d209302d00c0022004), (442,0x6f5c1d40e90498168022004), (443,0x37ae0e90498168022004), (444,0x4a00d004101c00a4022005), (445,0x1bd7da8ec935edac7ce803e81dc0ec07482a41260580248118022005), (446,0x6bdb58e0f804981c80b2049), (447,0x6f5f6a3b24d7b6b1f3a00fa07703b01d20a9049819c0920300138044010005), (448,0xdebebd81d60e9054824c0ca0590248044010005), (449,0x6f5f5ec0eb07482a41260650248044010005), (450,0x37afb51d926bdb58f9d007d03b81d80e9054824c0ce0580248044010005), (451,0x37ae0f907583a41900a904981640aa011), (452,0x4d80ec03b01c00dc04c016), (453,0x6f5f5ec0eb07483201520930180044010005), (454,0x3649af6d63e6882f00fa07703b01d20e60720324152093)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 372 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1800b985762a213f09a04ce26012f89684b2255129093848c24011d88e04281d70c8063831a18c0c486202e815e0a8854029c14d0a4050827011e08e846022610d086042c214109083041420210007a03cc1e40ec072038c1be0b705902c414605b020007400a003 else (if page<2 then 0x32c9950c8c63f31c18dcc6c63431918b8c506242fe97c0bd45ca2da96c8b5c5ad2d39694b2458f2c695fcafa5682af1510a7053429914b4a2e4e525d929894847323891b48d246722a913887242520a0fac7d43c51cc0e4c7223341968ca864a3241908c80638305 else 0x43821a10ce86543221650ae84a424a12108884342120fd07a82e41620a505081d40e2059028813407a0150088014001ff4fea7f43ee9f20f7a7933c59e24ef47753b89db4ed675b3ad1d48e7673639a1c88dfe6a23501a7cd3a69c34d9a3cd1a67c33899a0cce663)) else (if page<4 then 0x5d5aea974aba05c5ae056deb4c59f2ccd656b115872bb15baad35682b39546aa254f29ed4f4a7753b29cd4e4a7153829bd4dca6d53629ad4d2a68533a9994c8a254ff26f534099f4cf26712d896a49723191868c045e226d132894448a23510e87e43e21ed0ec875 else (if page<5 then 0x7643b15d4eea574d3a65d2ce9573cb975ca0e066fa37cdbccdd96d93695b12d706b6b5b1ad4d696b4359dac6d626acb561aaed4f6a73535a92d486a33515a84d3b69531ad8ccc65632318d8a4c47622b0fd85cc2760fb06d830bf95f72f51770bb65daaed1762bb0 else 0x850427e13d09d84d4252123090847c23611908b84341fa0f1071835c1960b9058813404e0210007f83fbdfdafc47c1be01ef8f7b7bcbdb1ed6f697b3bd99ecaf607ad3d39e98f4a7a4bd21e88f3b79d3cb9daced1))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3973 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3973 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3973 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3973 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3973 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 24, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 3973 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 344) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg344 : ∀ k : Fin 5, 3973 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 4104 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (344+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 349) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 3973+(i-3973)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-3973) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg349 : ∀ k : Fin 23, 4104 ≤ seedRef (349+k.val) ∧ seedRef (349+k.val) < 4257 ∧ seedMask (349+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (349+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 349 ≤ i) (hi : i < 372) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg349 ⟨i-349,by omega⟩
  rw [show 349+(i-349)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4257, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs344 : i < 344
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs349 : i < 349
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
theorem osLen : os.length = 83 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 19, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<83) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<83) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State3]
  by_cases h : i<4257
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4257 < 83 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4257) hj
    change Sat f (wantedMask (i-4257))
    rw [q]
    exact outGood f good _ hj
