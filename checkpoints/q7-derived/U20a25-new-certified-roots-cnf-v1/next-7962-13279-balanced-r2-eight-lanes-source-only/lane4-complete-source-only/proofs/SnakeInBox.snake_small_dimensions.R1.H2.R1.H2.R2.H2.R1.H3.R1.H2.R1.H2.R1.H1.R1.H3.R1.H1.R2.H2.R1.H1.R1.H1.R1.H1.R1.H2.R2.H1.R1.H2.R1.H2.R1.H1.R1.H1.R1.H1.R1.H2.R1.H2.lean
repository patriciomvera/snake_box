import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x6c00c004, 0x23004100c8058022005, 0x23805c0208074022005, 0xcd1026007c03b01c00dc04001f00e8058028005, 0x1bd713380e00600290100064028005, 0x6402a005, 0x37af9a203a00f006e032010007c032005, 0x25006701800a4032005, 0xa404a005, 0x25011801c00dc0600290100064010007, 0x148044012007, 0x8c00e006e02000c8050022007, 0x47823003e01d80e004001f00e806402c007, 0x1b806402e007, 0x3380dc04e007, 0x334411804c024c0b003801b8080014008, 0xcbb04401200500180080018008, 0x4400a0030010004401c008, 0x19a208c0260070037010007c028008, 0x19a2125046013006001c007c028008, 0x94019c08203801800a4048008, 0x9403a812606801b80c0052008, 0x930248044014009, 0x930148064014009, 0xd4d03a01c20c405c028013209304880a4014009, 0xcd106601700a004980a4014009, 0x112009, 0x334411804c024c0b004901c00dc04000a, 0x668825010007a02f81780b8058028012606701c00c005200a, 0xd3702a005000b, 0x34d800b, 0x23802000e806802800c, 0x4700b6041010007402800c, 0x4700aa04d01e008003a00c, 0x26807402200d, 0x27807c02200f, 0xcbb6524120010, 0x65d8120010, 0x6eaf3a014007c83d01c20d805b829012607101b80c0030011, 0x208084032011, 0x20808403a011, 0x20808403e011, 0x2080c4052011, 0x1a6c02080e8062011, 0x388104062011, 0x1a400540104062011, 0x126013, 0x1bd702d80f807803b019008003a014, 0x74032015, 0x154032015, 0x1bd702d80f807803b019008003e016, 0x9b01d807c03801b80c804c016, 0x1b807c032017, 0x2b80dc032017, 0x6688130018, 0x20808403a019, 0x20808403e019, 0x334410006082f81700b0050027c13409604a024010c01c, 0x668813801c, 0x20808403e01d, 0x3757a6c08003e41ca0e005b82a014009f04982440e406a01b80c405201d, 0x1bd704001f40b805b01f00f007601d, 0x10407a01d, 0x3e81740aa01d, 0x3e81740b601d, 0x19d010e83f81c00be05b828012601e, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x13e01f, 0x6eac1f60bb038810407c03c01c00dc060020, 0x14003f81c408203c01c00dc060020, 0x7c83a41ca0a804982000e403e01e00dc060020, 0xa0020008203e01e00e0060020, 0x608104062021, 0x608204082021, 0x36420f807803a80f006701b80c0052024, 0x66025, 0x14a025, 0x3380dc052027, 0x69b0150028, 0x1a6c02080e8062029, 0x388104062029, 0x34819c092029, 0x3881a4092029, 0x3881a40ce029, 0x5c010007103701b00d0030, 0x1a6c0388104074031, 0x1a4005401c4082031, 0x608204082031, 0x162031, 0xec06e033, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0xbf02000fe07a038819c07c037, 0x3b819c0ae037, 0x3f81dc0ce037, 0x4001fa0e807282f016e0b00548280126037, 0x5f82dc14e037, 0x7b82dc14e037, 0xd3668fc17403a, 0xd37690417403a, 0x3f81f40f603b, 0xd2002b815803b, 0x17603b, 0x1f408203d, 0x60820408203d, 0x17a03d, 0x6eac2fc0fe03b01ac0bc03e, 0x5f80fe07a03b01b80bc03e, 0x5f810007f03b01b80bc03e, 0x2fc08003f81cc0bc03e, 0x5f810007f03d01d80bc03e, 0x2fc08003f81d80d603e, 0x5f810007f03d01d80dc03e, 0x7282dc12603f, 0x494040, 0x4081f40e2041, 0x4081fc0fa041, 0x6082f4162041, 0x6082fc162041, 0x6082fc17a041, 0x80830417a041, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0x3881a40ce049, 0xd646a6c19804c, 0x6b1819804c, 0x6b1819c04e, 0x3f81bc0ce04f, 0x1a2051, 0x1b2204981680ac054, 0x35edac706b03500ac054, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0xe605b, 0x1be05f, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0x998494060, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0x3757ac7072824c0d4066, 0xda76c841cc066, 0x3f81c40de067, 0x358c1f008003c41d00b004881fc0de067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0x34d806b, 0x3757ac8d4d86701c20a004e824c0e206d, 0x4081fc0e206f, 0x6c8f4d810106081e00e4070, 0xdbf6c8c1e0070, 0x6dfc1e4072, 0xd926b1c126073, 0x6c88126073, 0x6d40126073, 0x1ea075, 0x1ee077, 0x1b7d07c03a8126078, 0x1b2307c03c81d4078, 0x9281f607b, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x3100c804c0240112086, 0x3100c80540260112086, 0x6520114086, 0x31c0ce04f024011e086, 0x21c07083041500a004c824c120086, 0x21d05f02b814009f04d0258120086, 0x126087, 0x6401a00b00500244118088, 0x1c80e303a01cc0d80648310126088, 0x4001d00c105f02f01700b00548290140088, 0x58824411e089, 0x24a08003e41d00d806082f817a0a004f825811c08a, 0x12608b, 0x6401a00b0050024411c08c, 0x18c06602b013808d, 0x67817c0a004f826812c08e, 0x8741dc0be05802bc14c08e, 0x57827c12208f, 0x2bc14e08f, 0xce803941700a90500264126091, 0x10e83a817c0bd050027c126091, 0x4001e20ec07403841820be05e02e0140091, 0x788304162091, 0x7883841a2091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x3300f90708280132093, 0x136093, 0x8003e41ca0e005f02f016e0b0054028013e093, 0x2000ff07c83d01d00e607002f81780b7054028013e093, 0x21d075030417c0ba058828013e093, 0x1fe0f907a03a81d00be05e82dc13e093, 0x33c0ff07082f813e093, 0x8003fc1f20f407302f81780b70540290140093, 0x10007a02f81780b80580290140093, 0xfc84001ca0b70580294140093, 0x22008003981780b7054029c140093, 0x2000f907b03a01ca0bc05b82a0140093, 0x11003d81cc0be05b82b8150093, 0x166093, 0x4420e907282f0170093, 0x1fa07e03ec174093, 0x7e83c41d00e50708334182093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x3640093, 0x8701e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x2000ff07d03b81c20be050027c134096, 0xdb03d817c0b805b82c814c096, 0x7c8364192099, 0x7c83841b2099, 0x8901f40be05e02ec16409a, 0x49609a, 0x30417a09d, 0x6082fc16e09f, 0x70837c19e09f, 0xe004001820be05e02e01600a0, 0x6a01d00b805802a414c0a4, 0x3941520a5, 0x17a0a5, 0x39418a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x5b82bc1520a7, 0x1a6c06082e81620a9, 0x7883041620a9, 0x7883a41ca0a9, 0x68f815c0ac, 0x30417a0ad, 0x3dc0fe077839819c0ae, 0x7883041620af, 0x6082fc16e0af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907283841920b8, 0x7e02000f907a03a01b00b8, 0x30417a0bb, 0x7f83f41f60bb, 0x7f02000fd07d03d01d80bc, 0x3f41820bd, 0x1ea0bd, 0x7f82000ff07d03d81bc0be, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083fc1f20c1, 0x3d41ca0c5, 0x7883841a20c9, 0x7c83841b20c9, 0x7883841a20cd, 0x7883b41ca0cd, 0x7883841a20cf, 0x7883bc1a20cf, 0x7f83c41de0cf, 0x70837c1b20d1, 0x3ec0fe07c03dc1cc0d6, 0x1ce0e5, 0x3b41d20e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x3d41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0xdebeeaf6a60ea, 0x37ae111, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x37ae129, 0x37ae137, 0x37ae141, 0x37ae171, 0x37ae17f, 0x438189, 0x44a189, 0x43818d, 0x43a18f, 0x438191, 0x438199, 0x440199, 0x44a199, 0x43819d, 0x43a19f, 0x44019f, 0x46219f, 0x4381a9, 0x44a1a9, 0x43a1b7, 0x4401b7, 0x4381c1, 0x4401c1, 0x4481c1, 0x4501c1, 0x4621c1, 0x43a1c7, 0x4521c9, 0x43a1ef, 0x4381f1, 0x4481f1, 0x4521f1, 0x43a1f7, 0x4401f7, 0x4381f9, 0x4501f9, 0x4601f9, 0x43a1fb, 0x4421fb, 0x4481fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x37adbab, 0xdd583c01ca0a804981a80cc031, 0x7282dc126061, 0x1bab072838016e0a8050024c102078, 0xce803941700a9050024c04201f, 0x4001e80e805e02dc1600a90520280126037, 0x1babce803941c00b7050024c0f001f, 0x1a9a09403e41d20e504980dc060029, 0x7c83a01ca0e105c0280132093, 0xdd5ea6b3440f907282dc1500a00498200060020, 0x1a9a08003e41d00e505c02a0126009, 0x1babce803e41ca0b7050024c0f001f, 0x10007e83941c20bc05c028013a093, 0xcd104a01f00f407403941c20bc05c028013209303c00dc060029, 0x1a4008003c41d00e507083041780b7052828012203b, 0x375610107c03a81c209303c00dc052020, 0x6f5c1d409303380f806e030014807c014008, 0xdd5e6881f00e507082dc1500a004981e004001f]
def ts : List Step := [⟨0x6eaf3440f8072838416e0a8050024c0f001f,42,0x8a816a0034036809b80ed0036009c01c003c02da00ac01d003d009605b802880760208043c03a805d0122057c07600cd02aa04b00ae80200126027c050015802b4038805600e10156048c0718094⟩, ⟨0x37560fd07c03a01ca0bc05b82a414009304081e0060020,33,0x4701d6026c07c00f900f40394031812601920364071810400ea017802e809102be029c050015802b40388056012301c203c8058006c00ec043c07600cd⟩, ⟨0xdd5e5d81f00e807283841780b7054828012608103c00c004001f,48,0x4a004c0418085023804040818026029603180a2001c024803c005d0162020a03e4057809b00f001dc05701700160038c05980bd016e01d8082010f00ba02440af80ec019a04a00ae80a7014005600ad00e20158048c07080f2⟩, ⟨0x1babcd103941c20bc05c028012603d,10,0xb48112015c00f0035804000ec043c07600cd⟩, ⟨0xdd5e5d81f00e807283841780b7054828012607801e00c004001f,12,0x9405c403a805e00ba02440af807601d80334097015d⟩, ⟨0x34d997608003c41d00e507082f81780b70548280126031,46,0x8e80cb021c02c407e80db022c046c07b806500d4040408180f1005a052c09f0132027005500a88148004c05100a18141018c02e807800b3017a02dc03b0104021e047c031812402c4016c079005d0122057c07600cd⟩, ⟨0x1a6ccbb04001e20e807283841780b70548280126031,25,0xfd02360404081814a029004f809e80f100c8041407f81740208043c08f812402c4016c079005d0122057c07600cd⟩, ⟨0x6eaf3a010007403941780b7050024c0f001f,64,0x3802e800a8105006602bc043006200c200d400800000068002001b00380188009c02e002e00b0026c0ba80a902c400c005e807500bc0174048815f00ec04a4096815d014e0080049809f014005600ad00e201580384055812301c60250079005b02e605c80b08104021e03b0066816f02d0058c0aa8156⟩, ⟨0x37579d007403941780b7050024c0f001f,43,0x1a002c0060015c026c05781120220044c0bb005a02e605c803b007500ba02440af8155026005740538093013e02800ac015a01c402b007080ab0246038c04a016102de05a00b181560208043c07600cd⟩, ⟨0x19a208c0260070037010007c03a008,3,0xc800a0038⟩, ⟨0xd6365d82200f107083441200300100074022008,5,0x240104004808c0085⟩, ⟨0x4001fe0f107403401700b705802bc1520a4,6,0xa5013e020403c408000f7⟩, ⟨0xd3602e815c0ac,4,0xcc03ec0348157⟩, ⟨0x375797608003e01d00e507082dc1600af054824c0fa07801e00c004001d,39,0x5e400c002600fa032008b017a015e026c03c00770094038c05980bd016e0410087807500bc0174048815f00ec03b00668128025c057405380a0004005600ad00e20158048c07080f2⟩, ⟨0x2000ff07883a01c20be05c02dc1600af054829013c086,10,0x5a011a019003040bd0100026804f407880f7⟩, ⟨0x1babce803a01ca0b7050024c0f001f,68,0x200140070032006c00e00620027005c016004d817d023c03a00be014c027e04f407880f702f600f0057007900f601f008480ed01f804300368177016e037806500d901c6047c03a805e00ba02440af807602aa04a4095815d008c029c050002002b0056807100ac02460384079016102de05a00b181560208043c07600cd⟩, ⟨0x1babd3609283f81c007a03b01780b705482800e203e01e00dc060020,17,0xf8021403c00858105015c02bc03b80b000900128082010f00bc01d8097015d⟩, ⟨0x1babd3667401d20e507082f016e0a9050024c0e201f,33,0x38018800d8013803400b800b802c017f02a6050807280da02e4032406c807600ea0174048815f02aa055807901610208043c07600cd02440480044815d⟩, ⟨0xdd5e7401ca0b7050024c0f001f,41,0x58007e01280210077007802b8076810c00da060004d808901f405f80b0816f014005600ad00a701c402b00b4016301c2038c082010f024601d402f005d0122057c03b00ec019a0558097015d⟩, ⟨0x674025010007c83a01ca0e005e02dc1500a0049819c06001e,28,0x1c8013c0218016019e059c06480d90208047c02f005d012201d80770045021e03b0066812500a205600ad009002b8023c05b815f⟩, ⟨0xdd5e7401d00e507002f016e0a8050024c0f0030,37,0x1b002e04d802b0043014604500c1010400ba02440ab012c01dc01140c0810f01d8033405600e1012402340470094024e0574091802000a205600ad009002b8023c05b815f⟩, ⟨0x1ca0e005e02dc1500a004f824c0f0031,21,0xa3019c016402d807601dc043c07600cd0158048c070808e02ae05600ad009002b8023c05b815f⟩, ⟨0x37579d007283801780b70540280126078,22,0xc181640308017404880ec019a04b00ae8045030202b009180e100a205600ad009002b8023c05b815f⟩, ⟨0x6eaf5359a207c83941b20b7054028012608003380c003a008,18,0x74807f0070015001c801702cc01d8091805d0122057c07600cd025805740288158⟩, ⟨0x1babcbb04001f20e507002dc1500a004f824c06201d,19,0x9c01f002f00ec017404880ec019a0238046815700a205600ad009002b8023c05b815f⟩, ⟨0x1babce803941c00b70540280126078,49,0xbc018406180138167005405900b3018702f600f003e010901da03f00c2805102b002480ad008d011c0240056015c02c0023c05b80bd0194038403b010401280174048815f02aa055809381230258057407700450302043c07600cd⟩, ⟨0xdeb899c126030014808003200a,12,0xc001c000800b00bc017403b00ec019a04a40960019⟩, ⟨0x3e41e20e8072838417c0bc05c0280126091,9,0xf601a8031806381250222043c07600cd⟩, ⟨0x37ae09303b019c07c03701800a403200a,16,0x6a003c0270000002c00240280030017a017803b00ec019a04b00968019⟩, ⟨0x7c83a01ca0e106482f81780b8050027c126091,24,0x17602e407a00f00180051c0a300e6028a04f00a7814e02a0041c08b80c90194036408f81250222043c07600cd⟩, ⟨0x6eaf4d997613383e41d00e507082f81780b8054028013e09303b00f8060019,30,0x5400a5013c027402a807f0318056804a80960316062801380290312005c00c80510040028007080e300ec03b00668123023e0174096015d⟩, ⟨0x1babd4de6881f20e8072838417c0bc05c028012607f01f00dc060020,50,0x1b80870006022800100220042008c00680240064020401e002601b805a40c500ae014801e0024004a01ba037c06f00b3017a02dc070012300bc01d80aa8129025404b80ae81720222043c07600cd0070059405280a602b803880ad00e1⟩, ⟨0x1babce803e41d00e507082f016e0a8050024c06001e,54,0x9d01390088028404600570100017c04b807e013806300c50095004e00f00398029007201300c700a602b803880ad0158031a032803b015b01c0048c03a805d0122057c0aa812f026005740770045007005940820156015402bc08300d70222043c07600cd⟩, ⟨0xdd5e7401f20e807283841780b7054028012601e,48,0x1c4020c052008400be0578052810100e001c408e80ef011801100a5813a021005100a080d501ec01cc07800d400b4016c0c780af020c02a806b80ca01c201d8082007500ba02440af813002ba03b802281250222043c07600cd⟩, ⟨0x37579d007c83941780b70540280126078,54,0x4200830126038804e809a014401c8037806e015a02a8077808c01d603a002200a501a002bc06b01400276022c06a00e401ca034c06d008901ea04840c80111024a032406500d901c2038c08201230128047c03a813002ba03b80228181021e03b00668188⟩, ⟨0x6eaf34426708003e01d00e507082f81780b8054028013e09303c00f8060020,37,0x13a016a034806300af013601e003b80ae024c04900b500380312012805b80e3021e017802e807601d80334096012e02ba05c805380a0004001440ac015a01c402b009180e1⟩, ⟨0x334412808003c41d00e507082f81780b8050024c12206701c00c005200a,7,0x49000f00c6018e043c07600cd⟩, ⟨0xcd104a02000f107403941c20be05e02e01500a004f824c0ce03801800a404200a,19,0x2d805a80fe007000ec014802a004c064c06480ca016602f405b8076021e03b00668155⟩, ⟨0x66882500f807803a01ca0e105e02e014009303c00dc060029,30,0x8a801a02d4009c01c000c0032000000b800a00ac013404d8030017a055405380200126027c050015802b4038805600e10156048c0718094⟩, ⟨0x1babcd1099c1f00e8072838417c0bc05c02a014009f04981e007c030,26,0xc9019402200654087805e00ba01d807600cd0258057401000510126027c050015802b4038805600e10156048c0718094⟩, ⟨0x1babcd103e01d00e507082f016e0a8050027c126078,35,0x49006a00c602d6009c04d816c00a400bc02c804b00b606580718076020801d402e809102be0554077010f01d803340538157014001440ac015a01c402b009180e1⟩, ⟨0x1babce803941780b70540280126078,25,0xc301d0036008f00c001a405340a0013b01b4065c0c880de01940364082011f02ac03b80228181021e03b00668188⟩, ⟨0x34d99a208c03e41d00be05e82a014009f04c024c06e031,26,0x5e0088018400440138019005e05ec028802002ae02f4065005e02aa03f0084807c007200e001e00ed021e01d807600cd⟩, ⟨0xf907883a01ca0e105f02f41700a8050027c126091,24,0x17002fc0590119020e04040a70149026604c409a80c8018a02dc09180fc01da01f003c810f00ec03b00668165⟩, ⟨0x37afac7d3702e815009303e80f80780370188074032011,27,0xdc043804101140010001803100b80004033801f001a00bc01600dd01be037802f0129025400e403b00ec019a00c80ae00e2⟩, ⟨0xdd5e6881f20e8072838417a0b7054028013e093,55,0x7400f808800fc014c0840107014805380cd00c5004e066c05280a602b803880ad01580332012801c8078007002bc0b280d101c204100ac815b01c0048c03a805e00ba02440af8155025204b80ae80ee00da0434084807c00ec02b8086003c01da043c07600cd⟩, ⟨0x4001fe0fc078838417c0ba057828013e093,8,0x1b60548073813b0200034806680ca⟩, ⟨0xdd5e5d81e20e8072838417c0bd057828013e09301f00e006001d,31,0x46405f8101017c052409981350190030806280270054012803c00af033a048c097015d00da03f0076810900f801e403b00ae0218043c07600cd⟩, ⟨0x1babcd103e01d00e507082f817a0b8050027c12607801f00dc060029,42,0x628027026c00a800d804a002e01dc02b009b033c017803b0155025804b80ae806d015c043001e00ed014e00800bd810901f8043c07600cd0126027c050015802b4038805600e10156048c0718094⟩, ⟨0xdd5e6881d00e507082f416e0a8050027c126078,51,0x1d004c006800c4052405780c5033a009c04d8052005e016402d019f0126027c0bd80510140055c0ac015a014e038805580ac0338038407181040246025003a805d0122057c0aa813002ba03b807e010900f801e403b00ae0218043c07600cd⟩, ⟨0x6eaf4d99d007c839416e0a8050024c0f0030,44,0x4c00a006280ea013404d801c00e2003600640ad001702c8014401000a001c202cc05e80b70208048c02e809102be0554096012e01dc043c07600cd021a03cc04c808b011206800cc0188008a06040ab015d⟩, ⟨0x33440f9075038417c0bd050027c126021,14,0x9b00c50198009c01c002a007201d80aa803c01da043c07600cd⟩, ⟨0x37579d007c839416e0a8050024c0f0030,33,0xe20148056803b81580092068403b007500ba02440af806d015c0430052808b011205740708121034006880cc018801dc043c07600cd008a06040ab0123⟩]
def os : List (Nat × Nat) := [(367,0x6eaf3440f8072838416e0a8050024c0f001f), (368,0x37560fd07c03a01ca0bc05b82a414009304081e0060020), (369,0xdd5e5d81f00e807283841780b7054828012608103c00c004001f), (370,0x1babcd103941c20bc05c028012603d), (371,0xdd5e5d81f00e807283841780b7054828012607801e00c004001f), (372,0x34d997608003c41d00e507082f81780b70548280126031), (373,0x1a6ccbb04001e20e807283841780b70548280126031), (374,0x6eaf3a010007403941780b7050024c0f001f), (375,0x37579d007403941780b7050024c0f001f), (376,0x19a208c0260070037010007c03a008), (377,0xd6365d82200f107083441200300100074022008), (378,0x4001fe0f107403401700b705802bc1520a4), (379,0xd3602e815c0ac), (380,0x375797608003e01d00e507082dc1600af054824c0fa07801e00c004001d), (381,0x2000ff07883a01c20be05c02dc1600af054829013c086), (382,0x1babce803a01ca0b7050024c0f001f), (383,0x1babd3609283f81c007a03b01780b705482800e203e01e00dc060020), (384,0x1babd3667401d20e507082f016e0a9050024c0e201f), (385,0xdd5e7401ca0b7050024c0f001f), (386,0x674025010007c83a01ca0e005e02dc1500a0049819c06001e), (387,0xdd5e7401d00e507002f016e0a8050024c0f0030), (388,0x1ca0e005e02dc1500a004f824c0f0031), (389,0x37579d007283801780b70540280126078), (390,0x6eaf5359a207c83941b20b7054028012608003380c003a008), (391,0x1babcbb04001f20e507002dc1500a004f824c06201d), (392,0x1babce803941c00b70540280126078), (393,0xdeb899c126030014808003200a), (394,0x3e41e20e8072838417c0bc05c0280126091), (395,0x37ae09303b019c07c03701800a403200a), (396,0x7c83a01ca0e106482f81780b8050027c126091), (397,0x6eaf4d997613383e41d00e507082f81780b8054028013e09303b00f8060019), (398,0x1babd4de6881f20e8072838417c0bc05c028012607f01f00dc060020), (399,0x1babce803e41d00e507082f016e0a8050024c06001e), (400,0xdd5e7401f20e807283841780b7054028012601e), (401,0x37579d007c83941780b70540280126078), (402,0x6eaf34426708003e01d00e507082f81780b8054028013e09303c00f8060020), (403,0x334412808003c41d00e507082f81780b8050024c12206701c00c005200a), (404,0xcd104a02000f107403941c20be05e02e01500a004f824c0ce03801800a404200a), (405,0x66882500f807803a01ca0e105e02e014009303c00dc060029), (406,0x1babcd1099c1f00e8072838417c0bc05c02a014009f04981e007c030), (407,0x1babcd103e01d00e507082f016e0a8050027c126078), (408,0x1babce803941780b70540280126078), (409,0x34d99a208c03e41d00be05e82a014009f04c024c06e031), (410,0xf907883a01ca0e105f02f41700a8050027c126091), (411,0x37afac7d3702e815009303e80f80780370188074032011), (412,0xdd5e6881f20e8072838417a0b7054028013e093), (413,0x4001fe0fc078838417c0ba057828013e093), (414,0xdd5e5d81e20e8072838417c0bd057828013e09301f00e006001d), (415,0x1babcd103e01d00e507082f817a0b8050027c12607801f00dc060029), (416,0xdd5e6881d00e507082f416e0a8050027c126078), (417,0x6eaf4d99d007c839416e0a8050024c0f0030), (418,0x33440f9075038417c0bd050027c126021), (419,0x37579d007c839416e0a8050024c0f0030)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 367 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x24c124c91048623f8f947bc3da1d10e7c7143841b68dac69433e1898c486203021780bb05cc2e116f8b7852625c11f88e446822a10f08384122020eb87583a61d20e106d83441a00c286082ec16a0ad855c2a213f09d83a41ac0c505b02ac15209003f002000a003 else (if page<2 then 0x424a11d0827fb3fd1fd8fea7eb3f39f3cf4a78b3c49e20f0e7853c21e0cf0077a3bc9daced27603ab1d54e2c7153871c20e026f03771bacdd06b13511a50d2668a3421818bfc5fd2f917c0bc05872ba95b4aac54129a9410a004fa27c93ac9884c025f929094249a else 0x62bb0b9842c055f1af0d76cba85b2abcd5e2aee5762b955c6ae156f2b69592ab45592abd558a9554a2a4d516a7953aa9c14d6a6852a2931496a47522a911484a2d515a879430a134fca7a53909b04d4a68d34099e4bd25cd2e0966486241d2088dd466a26512e869)) else (if page<4 then 0x7623b05d7aea974cba25ce0e6f725b8f5c78e3a71c38bdc36e016fb37b5ba4da96cf3665b26d5a6ab34c5a5cd2c693b491a44d21690347da3cd1c68db469a30d0f6833415a08d03680b4019fccfc67d33e59eccf367833b19d4cd966632e9956ca8644b1ed8e2c6a else (if page<5 then 0x8e9472238d1b98dac6d235d1a48d1c68a32f1918c5c61e30b17e8aec4061e90e786a43361810b383a417a0bb05b82cc1620af05682ac03dfd8fe87efbf79facfcd7d6be95f08f647af3d75eb8f5b7ac3d19e7af3a79c3cbde4cf18789bc45e12f027713b75db8ed1 else 0x4bda5e52f1977cbaa5d12e7971cb6a5a52cf9664b265912bb95cca7652128593cc9e24ed274939499e4cb256929492e495249923c91247f23e91dc8ea4712328f9c7aa3c71e18f0477e3bd1d3))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4753 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4753 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4753 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4753 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4753 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 30, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4753 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 350) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg350 : ∀ k : Fin 3, 4753 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 4798 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (350+k.val)-4753) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 353) : 4753 ≤ seedRef (i) ∧ seedRef (i) < 4798 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4753) := by
  have h := origin1Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4753 ≤ i) (hi : i < 4798) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-4753) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4753+(i-4753)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-4753) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg353 : ∀ k : Fin 14, 4798 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 4855 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (353+k.val)-4798) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 367) : 4798 ≤ seedRef (i) ∧ seedRef (i) < 4855 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4798) := by
  have h := origin2Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4798 ≤ i) (hi : i < 4855) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4798) := by
  simpa only [show 4798+(i-4798)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4798) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4855, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs350 : i < 350
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs353 : i < 353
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
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<53) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<53) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State3]
  by_cases h : i<4855
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4855 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4855) hj
    change Sat f (wantedMask (i-4855))
    rw [q]
    exact outGood f good _ hj
