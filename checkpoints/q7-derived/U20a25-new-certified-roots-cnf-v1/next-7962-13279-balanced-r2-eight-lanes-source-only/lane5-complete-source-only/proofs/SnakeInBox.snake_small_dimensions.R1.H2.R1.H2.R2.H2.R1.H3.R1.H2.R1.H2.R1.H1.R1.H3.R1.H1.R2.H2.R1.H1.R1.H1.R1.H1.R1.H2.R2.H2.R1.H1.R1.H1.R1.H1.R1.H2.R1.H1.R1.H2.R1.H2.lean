import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x6402a005, 0x7402a005, 0x6f5c0e80710360194092005, 0x24c06601b00b804e006, 0x5c01e007, 0x9c01e007, 0x1b80a404e007, 0x4600b00380100064028008, 0xd4e69b41900930308064028008, 0x1bd7d91038412606100f8074032008, 0xd360460126058010007c032008, 0x19a208c0260070037010007c03a008, 0x4a00d00380148098048008, 0x930148064014009, 0x9302480a4014009, 0xcd106601700a004980a4014009, 0x2480a4032009, 0x112009, 0xcd1046013009302c012403e00a, 0x6a734db9a208c03e41c20d904980dc04000a, 0x1e00b, 0x3600b, 0xd3702a005000b, 0xd600b, 0x1a6e05d02b815800b, 0x34d800b, 0x4700b803c010007403400c, 0x11a00d, 0x47807c02000f806802c00e, 0x4780bc03e010007c03400e, 0x11e00f, 0x65d8120010, 0x2080c4052011, 0x388104062011, 0x1a400540104062011, 0x126013, 0x1ac608e02b412208d02a80f0040014, 0x8240e803c01c00c8048014, 0x74032015, 0x4780bc03e010007c034016, 0x1bd702d80f807803b019008003e016, 0x1b807c032017, 0x5b80dc04e017, 0x334419806c02fc126018, 0x6688130018, 0x8c0160070037010007c03a019, 0x1a6c0a0024010004101f00f0074019, 0x6f5c0f403e01e00ec06401a, 0x1d807c03a01b, 0x2d80ec03e01b, 0x1ec07601b, 0x668813801c, 0x20c03f81f407c03c01d80dc03e01d, 0x1bd704001f40b805b01f00f007601d, 0x3e817409a01d, 0x3e81740b601d, 0x3e81840ba01d, 0x674013c01e, 0x3f817c09e01f, 0x3f817c0ae01f, 0x3f817c0b601f, 0x3f81840be01f, 0x608104062021, 0x194052025, 0x14e027, 0xd3702a00d6028, 0x1a6e07582e8150028, 0x69b0150028, 0x2080c405a029, 0x2080c405e029, 0x1a6c02080e8062029, 0x388104062029, 0x348194092029, 0x67f015802c, 0x38810406202d, 0xd2067f415c02e, 0x38810406202f, 0x608104072031, 0x34dc0a80388104074031, 0x1a6c0388104074031, 0x60810407a031, 0x60810407e031, 0x1a4005401c4082031, 0x608204082031, 0x3881bc0da031, 0x162031, 0xec06e033, 0xea033, 0x2ec07803b81980ac036, 0x3e41d40b70500264126036, 0x10e839817c0b705702a0126036, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0xd37690417403a, 0xbf02000fe07d03b017807c03b, 0x3f81ec0b603b, 0x3f81f40f603b, 0x17603b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x5f810007f03d01b80bc03e, 0x5f810007f03d01d80bc03e, 0x5f810007f03d01d80dc03e, 0x494040, 0x5f010007d03601940b8041, 0x37560fc04001d00d6041, 0x6082fc17a041, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0xd646a6c19804c, 0x3e81b40ca04d, 0xd646a6c19c04e, 0x6b1819c04e, 0x1b2204981680ac054, 0xb6057, 0x1b2059, 0xdeb83a412605a, 0x1bab07e02000d605c, 0x1ba05d, 0x1be05f, 0xf004001c20de06c0340140060, 0xf004001c20de06e0360140060, 0x998494060, 0x6d4b6460ea03901a80cc064, 0x36a5b2307303900cc064, 0xda76c841c8064, 0xce065, 0x1f40ea065, 0x3f81c40de067, 0x1ce067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0x1baad9083c81d40e905481e00e406a, 0x6c8c1f20f207503a415206a, 0xdbe6d3c1d406a, 0x6d4c1d406a, 0xde06b, 0xf606b, 0xea073039012606b, 0x34d806b, 0x1da06d, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdbf6d441e0070, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x6d40126073, 0x1ea075, 0x1ee077, 0x1b7d07c03a8126078, 0x1b2307c03c81c8078, 0xdd56c841f0078, 0x9281f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x31c0ce057027811e086, 0xd9165d81d6086, 0x126087, 0x6a01d00b805802a4148088, 0x3500e805802a414c088, 0x43a0ea05d02b815808a, 0x4420ea05d02b815808a, 0x4480ea05d02b815808a, 0x8901d40c105f82dc15808a, 0x12608b, 0x6401a00b0050024411c08c, 0x56827412208d, 0x3b415a08d, 0x8c41dc0be05802bc14c08e, 0x6782bc12208f, 0x10e83a817c0bd050027c126091, 0x3e00f10758384182091, 0x70834419e091, 0x7883841a2091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300f90708280132093, 0x136093, 0x2000fd07c83ac148093, 0x166093, 0x39416e093, 0x358e0f907503a4192093, 0x6b241d4093, 0x1e6093, 0xdd56df74d8093, 0x6c8b58e093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8941e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x708364192099, 0x49609a, 0x30417a09d, 0x6082fc16e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x23107202b01500a5, 0x2b41520a5, 0x7e01fa0f907403841920a5, 0x6a01d00b805802b41520a6, 0x7382dc1520a7, 0x7382dc15e0a7, 0x7b82fc16e0a7, 0x3a41ce0a7, 0x3bc1ce0a7, 0x7c83a41ce0a9, 0x7c83c41d20a9, 0x1b4ed9083e41d20a9, 0xd3602e815c0ac, 0x30417a0ad, 0x7c02000f107703a01a00ad, 0x1d60ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x7883bc1ce0af, 0x1d60af, 0x7c02000f1076039c1a00b0, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7e02000fd07c83d81d00b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x1d60bb, 0x3f41820bd, 0x1ea0bd, 0x4940c0, 0x3f810007e83e41d60c1, 0x7c83841b20c9, 0x7883a41ce0c9, 0x7883841a20cd, 0x7883bc1ce0cf, 0x3f010007c83d81d00d8, 0x3f810007e83e81d80dc, 0x21d07903a81cc0e4, 0x22107903a81cc0e4, 0x22507903a81cc0e4, 0x23007903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda76c841cc0e4, 0xda86c8c1cc0e4, 0x7c83c41d20e7, 0x3dc1d20e7, 0x1d60e7, 0x3dc1de0e7, 0xdebeeaf6a60ea, 0x1da0eb, 0x1de0eb, 0x34d80eb, 0x364a0eb, 0x410119, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x432127, 0x422129, 0x37ae129, 0x428141, 0x430177, 0x41217d, 0x37ae17d, 0x37ae17f, 0x44018f, 0x44818f, 0x440191, 0x448191, 0x462191, 0x44a199, 0x45a199, 0x462199, 0x44219d, 0x44819d, 0x46219d, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4481e1, 0x4381f1, 0x4401f1, 0x4481f1, 0x4521f1, 0x4601f1, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4601f9, 0x4421fd, 0x4481fd, 0x4601fd, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36fdb53, 0x37adbab, 0x11083e01c20b7054028013a093, 0x36c0ff07382dc14c093, 0x10007e83e41d40e807382dc152093, 0xd4d66882300c804c024c0b001f, 0x10007b02f81780b70580298140093, 0x118889043810007e83e41d40e905b82a4140093, 0x358c19c0be02f014009d04982000fa065, 0x7c02000f907883ac1820a9, 0x8003f41d60e105e028013a093, 0x19d005b8280126030, 0x65d81fa0eb07202a0126078, 0x4001f20f107703b01cc0be05e02dc1600ae05602a0140093, 0x69b82f80a804001fc0fa0710328104078031, 0x2000f907502f81780b705802a4140093, 0x67402000e005b8280126078, 0x2000fd07c83a81d00bc05b82a0140093, 0x34d810007502f81780b70580280126036, 0x6742000f607883a01ce0d005b82c0126036, 0x6701780ad0500274126091, 0xce804001f20ea07403841780b70540280126061, 0xcd1089423010007c83d81d00e105c028012603801b80a404000a, 0x1babce808902000ea05e02dc14009304881f4076032]
def ts : List Step := [⟨0x1babce804001f80f907503a01c20bc05b828012609101d80dc05200a,19,0x3b80b1810102c8044c052014e018803ac0608146009e01000ac00f700d6034005f0058⟩, ⟨0x22408003c41d40e807383401780b70580280126091,20,0x162029c05980fc015e039806900e901d4034c09d8136023e048405480b001d603dc06800be⟩, ⟨0xd3667402000f907503a01c20bc05b82a0140093,61,0x710094052800700c7001000000010117004e03e404e802e0222043c07e80f2002202f40b1813f024605980770041017204100410096011e03140b2802100b0009002a0048008a006c04a0147004a02c006480eb018205140a30057009e0100029015800d603dc0af005f00fe058806800be⟩, ⟨0xce804001f20ea074038417c0bc05b82a0140093,55,0x3802080120094020000c007000da005407c809d005c03f407900bd027e048c021013602a6034c075814600ae013c02a804002b003dc03581490296030c0af005f00fe058806800be013405300898118010c03b8081810a029c031c063014a0290059c06200c1⟩, ⟨0x3591a9b0ce02f014009d04982000fa065,14,0x36007300f601c806600cb017401ac06800be02380538063814a⟩, ⟨0x6a734db9a211284001f20f6074038414009301f00dc04001f,16,0x3c005800b802b002a00b807e80bd027e048c0898115029c031c0a50148⟩, ⟨0x353619c07e03a81780a004e824c100066,16,0xf4020003d8169019802f805d00c30214053805200c701340530063014a⟩, ⟨0x6b235361f008003c41ce0e105801f40da065,5,0xfb00e403a40398095⟩, ⟨0x1a9bce808902000ea07403841780ba05b82a014009303f81f40d401d,41,0x166004203ec012007200c000e0031806500ce05b0045008402b602000a2814600ae0154029015800d603dc06800be0292052c061809a0298047004301030214053806380c602940310060813b⟩, ⟨0x67402000f907503a01c20bc05b82a0140093,51,0x1f003f007b00d0005403d0092012200640b6803502d604e0093816a014c00ec07600ed01a405a007700860206047408980a40214053806380c6029405200b3805f00fe05880af00c40182051802a804000a6056003580f701a002f80a580c3⟩, ⟨0x34d99a207c83a81d20e707082f016e0ad050024c12207803800d803e008,28,0x6a002c0b08088029c049804e00c50260023004b005d020c037007700bb0180031006480eb01ee025003f805f01a002f8017005b⟩, ⟨0x69b33a010007c83a81d20bc05b828012609103c01c006c029,37,0xb006a05380b080c5024e023c0818101020805bc070803b001e0398069002e00fe057c02d805f0188032407b80c1028c015c0ae801b01200250032004802b001ac06800be⟩, ⟨0x1a6cce804001f20e907382f016e0a004981c0076032,24,0x6200cc0310079014c053801d80c501da034804b0153020c037007700c900ae0148029815800d603dc06800be⟩, ⟨0x69b33a010007c83a81780b70540280126078,43,0xa8015803b00f200b8069014e017a034c0628125026c023c0810101020805c402c01700042009002a0048008a02500a380c4019203ac0608145028c015c020005200a6056003580f701a002f80b7015d⟩, ⟨0x33a010007c83a81780b70540280126078,60,0x20010003005600b200a400f80680062020001f00620066006002180a60076014002480ed01a4025c0a9810601b803b80430099020601e408e8115013401c0085014e0298030806380c6029405200b9016e0188030402b805500800148029815800d603dc06800be02ba05240a580c3⟩, ⟨0x67402000f807b03c41d40e805e02dc14009304881e006c029,55,0x33c016802e00de002c0250035001c0584021016000ba02ec060004f023005380508041010404c4008812302cc04100478094013e032405c815d028c006c075807f00be00ec06900e101cc057c02b80f700c801200a4014a018c028006080c402b001ac06800be⟩, ⟨0x67402000ea07402f016e0a8050024c0f0036,73,0x1c003a01ec01a80b1004003f80a781420244007c072813a027a00d005100a401c601a40308109013c05d001f80a601c200ec07680e601a401fc0af805f00ae0154020005200a603dc08a0115023a0538050806400900114082008f013e02e404480540128032404d80210048051c0a4014a018c02800b980c10188056003580d0017c05140a3015d⟩, ⟨0x2000f607883a81d00e706802f81780ba05b82c0140093,14,0x71813c0158037406d01370268054c06980b001d603dc06800be⟩, ⟨0x8003e01e20e8073838416e0b005702b41500a004f0274126091,11,0x3f005380ea016204e808f01200164053c05480b9⟩, ⟨0x19d00cc04001f00ea07402fc16e0a8050024c0f0037,79,0x9805880760006008001e812200020078014813d001000b0074800e01ca0128052006f00c4018c05e0031001a00c801a8177014c038401d80ed01cc034802b804f0080014802981130228045408c014e0142019008200b90112015004d80210048051c0a2815d008202080478094013e03240088146003603ac07b80580090056002281480294031805000c1018801ac06800be⟩, ⟨0x33a010007503a01780b70540280126078,42,0x75013c021204dc0bb00d302f005d4091816601d603dc02b806400900114082008f013e02e404480540128032404d80210048051c0a4014a018c02800b980c10188056003580d0017c05140a3015d⟩, ⟨0x19d008003a81780b70540280126078,66,0x8b011a000a0168003805800d2007c018803e00c400cc053003b001c03b4069001002a601bc03b80dc020e03e803c808702f20104041810401040224023808f00a80120022801b0128051c0a4011d023004540a5014e01360318050809f014005cc06200c90182015c027805500800148029815800d603dc06800be⟩, ⟨0xce804001780b70540280126078,78,0x3f805f0074003401a80cc00f6019804e8063019a004405e80a600760354094012501da034809d813d00c0056805b804d012e012c0108049008c011c011011c022600680220099014805380a4809a018e052c0a500a0019005200ac80a8021c0434086010b021003d007400e402f402a405d00c0018803ac0608145028c015c0278055008001480ac006b01ee034005f015d⟩, ⟨0x8003e41d00e705e82dc15e093,15,0x4cc0a080ce01e4036807700bb018003ac07b006e00d603dc06800be⟩, ⟨0xd3667402000f907503a01c20bd05b82a0140093,38,0x48028022601e0017014e01e2004405e80c5027c04940478100020404100be00e1008a006c04a00c4019203ac060804f0080056003580f601c403cc01a80d101ee034005f0146⟩, ⟨0x67402000f907503a01c20bd05b82a0140093,23,0x4fc05700f202f803b8081810a029c031c063014a029005f405800c401d6030407b00e201e603dc06800be⟩, ⟨0x6eac1f80e904980ec06201d,12,0x6e00e403c80a4029c0154029005300d603dc06800be⟩, ⟨0x34d80fc07c83a81d20e4054024c06201d,15,0x4180820096011e03140bf80540090011404a0147019201ac06800be⟩, ⟨0x33a010007c83a81c20bd05b82a0140093,30,0x4b810601320140081809a02fe04280a7014c018e03180a50148030005f80a4814b0186031003580c102b003d401a80d101ee034005f0146⟩, ⟨0x19d008003e41c20bd05b82a0140093,55,0x3c400a813f00b805fc09d813900c002dc0268098009600840248046008e0088089801a008802640a701490134031c0a5814a0190052008280a8021c043408400e8030202a406200eb01820514020015801ec03d407100f300dc01ac01a80d101ee034005f0146⟩, ⟨0x67402000b70540280126078,67,0x18401e00a6013c01d401d8150019c02d405b0133016804e409e80da01d4039c05c8104004202240bf808f004801500708048008a02500a38148023a027c0a500a4029c026c05400c6014202800c1003500dc03cc06880e201ea05ec05480bb0180031006480eb018205140a3005700aa014c0ac006b01ee034005f015d⟩, ⟨0x19a20ce04601f80ea06402f014009804982000cc05801c00dc04001f,5,0x16b006a0548017802e⟩, ⟨0xd3667402000f907503a01ce0bc05b8280126078,70,0xb300b9012c00c00288036006a0554041008f014a028c06280ca018e046408d814e022004480878113030803e403c002e01fa02f402e814002480498097812b025804b4095012901b003b80a880d9010c02ec06000c901d603040a3004f00aa0100029005300d60574076803b01a4025007080e601d805700c1805702b003dc06800be⟩, ⟨0x69b33a010007c83a81d00bc05b8280126078,42,0x3c000c01fa044c00980db005c053805500d4017a031409f012e024a023c08001020208061406b00e10128031006480eb01820518020006b02ba0398076003b01a405700c1805702b003dc06800be⟩, ⟨0x36e0ea07402e81700b005702a414c08a,5,0xd8025802b40990130⟩, ⟨0x33a010007c83a81d00bc05b8280126078,56,0x5e01e001700fd017a0500092012c025a00d406c016b015e049c0b5005d030e03b80a880d9010c040c089810a029c031c063014a0290061805800bb0180031007580c1028c013c02a804000a601ac0ae814b01860398076003b01a405700c1805702b003dc06800be⟩, ⟨0x19d008003e41d40bc05b8280126078,39,0xd40b0817f00420144011808b0290023404c814a013603180470154015e049c04980ff0204040406f80e001bc06200ae00b00188032403580f701a002f80608145028c015c0ac0183⟩, ⟨0x6a734db9a20fc06d82000f907b03a01c20be05b824c04000a,14,0xa805e01fa02ec06000eb01ee034005f0113029c031c0a50148⟩, ⟨0x33a010007c83a017c0bc05b8280126078,68,0x108019c0408056010a01a803180a601e002780c50060009a012c027004c012e02900ab00f80278050809f812f026e04d409b013401a603ac060805700aa0100029005302b001ac07b80d0017c05740c18108015002a40a28146003405240a580c801c803d0074011c023a0538063814d013202680a50148021a04380c480c4⟩, ⟨0x8003f41f20f607583a01820b7,4,0x27e050c07780f8⟩, ⟨0x1a9cd36e6883e210007c83d81d00e1050024c03e00a,15,0x1c000a00f900f003f405e813f024a04ec09e8113029c031c0a50148⟩, ⟨0x1b52d9185f01cc0e404001fc0fa07a03881bc078031,5,0x8400ce020402b0085⟩, ⟨0xce804001f20f607583a016e0a004981fc0f001f,63,0x1f409c001502d402e002f807400fe00f001f807c00d006380318060009a012c010804e0098008c04b8156031a02900c600c100aa0100029005302b001ac07b80d0017c05740c18108015002a40a28146003405240a580c801c803d00740113023804740a700c7029a026404d014a0290043408700c4⟩, ⟨0x334410007e83e41d60e807082f01600a90530280126061,23,0xa00050013005c035c05580bd027e04b80928035028605100ab80f8017e03dc06800be021a052c064010e⟩]
def os : List (Nat × Nat) := [(357,0x1babce804001f80f907503a01c20bc05b828012609101d80dc05200a), (358,0x22408003c41d40e807383401780b70580280126091), (359,0xd3667402000f907503a01c20bc05b82a0140093), (360,0xce804001f20ea074038417c0bc05b82a0140093), (361,0x3591a9b0ce02f014009d04982000fa065), (362,0x6a734db9a211284001f20f6074038414009301f00dc04001f), (363,0x353619c07e03a81780a004e824c100066), (364,0x6b235361f008003c41ce0e105801f40da065), (365,0x1a9bce808902000ea07403841780ba05b82a014009303f81f40d401d), (366,0x67402000f907503a01c20bc05b82a0140093), (367,0x34d99a207c83a81d20e707082f016e0ad050024c12207803800d803e008), (368,0x69b33a010007c83a81d20bc05b828012609103c01c006c029), (369,0x1a6cce804001f20e907382f016e0a004981c0076032), (370,0x69b33a010007c83a81780b70540280126078), (371,0x33a010007c83a81780b70540280126078), (372,0x67402000f807b03c41d40e805e02dc14009304881e006c029), (373,0x67402000ea07402f016e0a8050024c0f0036), (374,0x2000f607883a81d00e706802f81780ba05b82c0140093), (375,0x8003e01e20e8073838416e0b005702b41500a004f0274126091), (376,0x19d00cc04001f00ea07402fc16e0a8050024c0f0037), (377,0x33a010007503a01780b70540280126078), (378,0x19d008003a81780b70540280126078), (379,0xce804001780b70540280126078), (380,0x8003e41d00e705e82dc15e093), (381,0xd3667402000f907503a01c20bd05b82a0140093), (382,0x67402000f907503a01c20bd05b82a0140093), (383,0x6eac1f80e904980ec06201d), (384,0x34d80fc07c83a81d20e4054024c06201d), (385,0x33a010007c83a81c20bd05b82a0140093), (386,0x19d008003e41c20bd05b82a0140093), (387,0x67402000b70540280126078), (388,0x19a20ce04601f80ea06402f014009804982000cc05801c00dc04001f), (389,0xd3667402000f907503a01ce0bc05b8280126078), (390,0x69b33a010007c83a81d00bc05b8280126078), (391,0x36e0ea07402e81700b005702a414c08a), (392,0x33a010007c83a81d00bc05b8280126078), (393,0x19d008003e41d40bc05b8280126078), (394,0x6a734db9a20fc06d82000f907b03a01c20be05b824c04000a), (395,0x33a010007c83a017c0bc05b8280126078), (396,0x8003f41f20f607583a01820b7), (397,0x1a9cd36e6883e210007c83d81d00e1050024c03e00a), (398,0x1b52d9185f01cc0e404001fc0fa07a03881bc078031), (399,0xce804001f20f607583a016e0a004981fc0f001f), (400,0x334410007e83e41d60e807082f01600a90530280126061)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 357 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x27293909c44e0261129494849f24c122890e45422510f88504001ef0f707aa3b01d10e2070a36f1ab8d4c68231618a8c145c02b614109f44f424111688a844c22111008704182080ff07a83a81d30e886c43521a60d2067032a1610a5051c24c10a05982c800a003 else (if page<2 then 0x4e026d13629954c5a5ed2ce95d49c23f91888c2452223908083e41c1fc8fb67d23e41e1cf087823b81db8eda7653ad9d60ea87513709b50da26c83621aecd666a934d9a60d1e68e3461a24d0a6833411950c9e62730f17ccbd25e72eb9754ba85ce2df1650aba529 else 0x67ab3959c4cdd66db365990cc665f32698dcc6562730e983ac10604b015808c035ddaed56acaf75712b4159eacc565aaed550aa5551aa8153aa875432a154faa6d535a9a94c2a5a528a939496a48523291147ea3d51e28e546ea3651aa89543ca074fd27d13d69df)) else (if page<4 then 0x819c06e00afd07dbbe71f2ef497a13c9de48f187883c19e04efb77d3be1de6eee7763b1dd84eba75c3ab9d40e9f74d3a4dd00e7d73db9ddc88e43720b8f1c72e287123859c2ae036f4b755b74d916bd3509a2cd136893441a1ed0e686b431a16d0a684b415a02cff else (if page<5 then 0x91748b644b223911488644120a8e547263911c78e046fa37b1bc8ddc6d23671b28d8c6c235f19c8ccc66232118f8c6c6163051818be45ee2cf1608adc5321d10d0866c32617b0b6854c29e14d0a5852419e0cd05f82f417609f04d826412e07903b81cc0e206b034 else 0x1413a09504681740aa03d01a80b3ec9ea4f2677d3bc9bb4d6a63530c97b4bc25df2b795949da4e526b930497e4bb25b92cc93e49b23d91d48e646322f))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4727 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4727 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4727 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4727 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4727 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 15, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4727 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 335) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg335 : ∀ k : Fin 2, 4779 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 4832 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (335+k.val)-4779) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 337) : 4779 ≤ seedRef (i) ∧ seedRef (i) < 4832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4779) := by
  have h := origin2Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4779 ≤ i) (hi : i < 4832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-4779) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4779+(i-4779)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-4779) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg337 : ∀ k : Fin 5, 4832 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 4891 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (337+k.val)-4832) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 342) : 4832 ≤ seedRef (i) ∧ seedRef (i) < 4891 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (seedRef (i)-4832) := by
  have h := origin3Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4832 ≤ i) (hi : i < 4891) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh3) (i-4832) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4832+(i-4832)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt3 (i-4832) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg342 : ∀ k : Fin 2, 4945 ≤ seedRef (342+k.val) ∧ seedRef (342+k.val) < 4994 ∧ seedMask (342+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (342+k.val)-4945) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 342 ≤ i) (hi : i < 344) : 4945 ≤ seedRef (i) ∧ seedRef (i) < 4994 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4945) := by
  have h := origin5Pg342 ⟨i-342,by omega⟩
  rw [show 342+(i-342)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4945 ≤ i) (hi : i < 4994) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh5) (i-4945) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4945+(i-4945)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt5 (i-4945) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg344 : ∀ k : Fin 4, 5037 ≤ seedRef (344+k.val) ∧ seedRef (344+k.val) < 5085 ∧ seedMask (344+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (344+k.val)-5037) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 344 ≤ i) (hi : i < 348) : 5037 ≤ seedRef (i) ∧ seedRef (i) < 5085 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-5037) := by
  have h := origin7Pg344 ⟨i-344,by omega⟩
  rw [show 344+(i-344)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5037 ≤ i) (hi : i < 5085) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-5037) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 5037+(i-5037)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-5037) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg348 : ∀ k : Fin 9, 5085 ≤ seedRef (348+k.val) ∧ seedRef (348+k.val) < 5140 ∧ seedMask (348+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (348+k.val)-5085) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 348 ≤ i) (hi : i < 357) : 5085 ≤ seedRef (i) ∧ seedRef (i) < 5140 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (seedRef (i)-5085) := by
  have h := origin8Pg348 ⟨i-348,by omega⟩
  rw [show 348+(i-348)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5085 ≤ i) (hi : i < 5140) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh8) (i-5085) := by
  simpa only [show 5085+(i-5085)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt8 (i-5085) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5140, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs342 : i < 342
  · by_cases hs335 : i < 335
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs337 : i < 337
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
  · by_cases hs344 : i < 344
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs348 : i < 348
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 44 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 44, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<44) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<44) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State9]
  by_cases h : i<5140
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5140 < 44 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5140) hj
    change Sat f (wantedMask (i-5140))
    rw [q]
    exact outGood f good _ hj
