import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x6f5c08802400a0030010005, 0xcd1046013005801c0080010005, 0x34012005, 0x248064012005, 0x114012005, 0xdebe68816e09803a016007803801b8080028005, 0x6402a005, 0x6f5c16e09802e01540780370100074032005, 0x19a208c02600c205701c008003e005, 0xcd104601300580248104040005, 0xa404a005, 0x4a00ce04901c00dc052005, 0x4a00e20680248104052005, 0x2a812408a005, 0x32812408a005, 0xdeb821808c02600b0038010007, 0x5c012007, 0x248064012007, 0x4600b00380100064028007, 0x2b806402e007, 0x1b80a404e007, 0x3380a404e007, 0x2b812408e007, 0x33812408e007, 0xcd1046013005801c0080028008, 0x4600b0038010006402c008, 0x4a00d00380148098048008, 0x4a00d003801800a4048008, 0x4a00d003801800a404c008, 0x5200d00580248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x4700b803c010007402800c, 0x11a00d, 0x11e00f, 0x65d8120010, 0x122011, 0x126013, 0x4600b0038010006402c014, 0x6f5c0e805c02c0154088014, 0x74032015, 0x15403a015, 0x4a015, 0xea015, 0x6f5c0ec05e02c015c08c016, 0x1b807c032017, 0x2b80dc032017, 0x1dc0ae017, 0x6688130018, 0x20808403a019, 0x20808403e019, 0xce80184042019, 0x104072019, 0xcd104001d00c105f02e01600a9052028013e09a04b025012201c, 0xcd104001d00c105f02e01600a9053028013e09a04b025012201c, 0x668813801c, 0x30810404201d, 0x3081740aa01d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x30810404201f, 0xb0038010006102a8134092020, 0xb0038010006102e01600a0020, 0xb0038010006102f01700b0020, 0x608104062021, 0x608104072021, 0x60810407e021, 0x608204082021, 0x194052025, 0x1a40ca025, 0xea025, 0x1a40ce027, 0x1dc0ce027, 0x388104062029, 0x104072029, 0x348194092029, 0x34819c092029, 0x1babcd1030417a06102080f8070030, 0x5c010007103601a00a0030, 0x608204082031, 0x4ce036, 0x104072037, 0x3f81dc0ae037, 0x5f82dc14e037, 0x7b82dc14e037, 0x5e01000790328160092038, 0x5e010007903a01a00b0038, 0x5f010007d03a01b00b803c, 0x1f408203d, 0x17a03d, 0x494040, 0x5e00f207403881a00b0041, 0x5f010007d03601940b8041, 0x4081c40c2041, 0x4081fc0c2041, 0x4081e40e2041, 0x4081f40e2041, 0x28812408e045, 0x288134092045, 0x1a40ca045, 0x28813c092047, 0x1a40ce047, 0xd4e69b4190048, 0x38814409a049, 0x38814409e049, 0x3881840a2049, 0x3c81a40ca049, 0x3c81a40ce049, 0x6d4b6460e607201c40d2049, 0xe603b01a00cd065031011804c, 0xe603b01b80d0066832818804c, 0xd646a6c19804c, 0x3e81740aa04d, 0x3e81c40da04d, 0xe703b81a00cf065031811c04e, 0xd646a6c19c04e, 0xb0038010006102f01700b0050, 0x1a2051, 0x35edac706b03500ac054, 0x3e81840ba055, 0x1e40ea055, 0x1f40ea055, 0x2f008003c81d80d0058, 0x3649af507003680c005a, 0xd926bdc1b405a, 0x1ba05d, 0x1be05f, 0x1b24d638380126060, 0xf004001c20dc06c0340140060, 0x998494060, 0x7083741b2061, 0x99c1c2061, 0x36a5b2307303900cc064, 0x1b40d2065, 0x3e81c40da065, 0x1dc0d2067, 0x1d2069, 0xdbf6c8c1e0070, 0x36fa1fc08003e81e40ec04e81f00f0072, 0x1b7d07c03c80f0072, 0x6dfc1e4072, 0xd926b1c126073, 0x1f40f2075, 0x1ea075, 0x1f2079, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x34c0e605702a014e086, 0x34c0e605b02b814e086, 0x38c0e606b032018e086, 0x126087, 0x6401a00b00500244118088, 0x6a01d00b805802a4148088, 0x3500e805802a414c088, 0x1f80d404001f20e806c02c0152088, 0x7201d00d80680324188088, 0x548264122089, 0x6482a4122089, 0x12608b, 0x6701780a004e826812808c, 0x66827412208d, 0x6781bc0a004f826812c08e, 0x67827c12208f, 0xce80284132091, 0x6082c4152091, 0x788304162091, 0x3e00f10758384182091, 0x708344192091, 0x788344192091, 0x70834419a091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x136093, 0x1aa093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x6c93592093, 0x6701b80bc0500274134094, 0x304172099, 0x7c83841b2099, 0x49609a, 0x7701f80e006e83681a809c, 0x30417a09d, 0x7781fc0e006f83681ac09e, 0x6082fc16e09f, 0x70837c19e09f, 0xe004001820be05e02e01600a0, 0x17a0a5, 0x1ea0a5, 0x7b82fc16e0a7, 0x3041720a9, 0x1d60ad, 0x1d60af, 0x7c01e20ee07603a01a00b0, 0x7c02000f107703b01d00b0, 0x4ce0b6, 0x7f830417e0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x1d60bb, 0x7f02000fd07d03d01d80bc, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x1c407203501900c5, 0x1c407203501980c5, 0x7c83841b20c9, 0x1d60cb, 0x7701f80e006e83681a80cc, 0xd7a6b1c1ac0d4, 0x9984940e0, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3a20eb, 0x34d80eb, 0x37ae119, 0x37ae11d, 0x37ae129, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x37ae17d, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x44219d, 0x44819d, 0x45a19d, 0x46219d, 0x43a19f, 0x44819f, 0x46219f, 0x4621a7, 0x44a1a9, 0x4521a9, 0x4621a9, 0x4621b7, 0x4481c1, 0x4581c1, 0x4621c1, 0x4421c5, 0x44a1c5, 0x43a1c7, 0x44a1c9, 0x43a1cb, 0x4421cd, 0x43a1cf, 0x4421dd, 0x43a1df, 0x4481e1, 0x4381f1, 0x4401f1, 0x4481f1, 0x4601f1, 0x4401f9, 0x44a1f9, 0x4581f9, 0x4421fd, 0x4481fd, 0x4581fd, 0x3345977, 0x33a19a3, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x36f9b23, 0x36fdb53, 0x1cc0e503b01b80da066831011804c, 0x6eab58e093, 0x5200d0058028012408c005, 0x10006f030417c0b8058027c13a09a, 0x6f5c0c20550208074032005, 0xdd5e6881820bd030808002800c, 0x364a0eb, 0x34dc0ba05702b0150028, 0x3f810007e83e41d60c1, 0x6d81fe0f905c02dc14c093, 0x6d4b5edac70bc03981c809303c81a00c2049, 0x1af6d6385e012607903881a00b0037, 0x1bd7074824c0b4011, 0xcd106602900b8050024c0d005802b8140092007, 0x12504600b005502480e0032007, 0x3300a90500264126091, 0xce809282300a10488160032010, 0xcd1046013009302c012403e00a, 0x37af9a204c024c0d0058028012404000a, 0x3757ac8d4d86701c20a004e824c0e206d, 0x1bd7dd5ec93591ac7d4de74013009303881a00b005002480c002000a, 0xce8046014209302c012402000a, 0x9302480a4014009, 0x6f5f34409804981c40d005802480e004000a, 0x1bd707503a412605a, 0x12505e00f2074034019c0b0038, 0x34dc0ba05b02b8158036, 0xfd07c83ac150093, 0x1a6e05d02b815800b, 0x6f5f5ec0eb0748324126091, 0x6f5c1f20eb07083201500a004982440d0058, 0xd646a6c2900f1068824c12206802c0124014008, 0x6f5f5ec0eb07482a0126010, 0xdebebd81d60e9054824c122059, 0x43a0ee07303781a00cf065032012604e, 0xce8067816e0a004981840be057, 0x1bd7d7b03ac1c20c8054828012609103881a00b0057, 0x1bd707c83ac1520a004982440e205802b812408e038, 0x37ae0e904981c40b4057, 0x1bd7d926bdb58f9d007d03c41dc0ec07483981c80b0054824c0b0049, 0xdeb83e41d60e1054828012609103881a00c005802a812408c037]
def ts : List Step := [⟨0x1bd7cd103e41d80e4070834019a0ca06402a414009904982440e806002c0154098044,20,0x5600a401c807f0146020803780d60216041c08100ef01dc02e409680b101a2033c05d00b0⟩, ⟨0xdebe7402000e106782e016e0b004c024c0e206802c012407000a,15,0x48401c80bf017c00cc01e8135025e00c802e00cf017402c00720117⟩, ⟨0x1bd707c83ac1c20c8054828012609103881a00c005802a814408e038,40,0x24c024c089807b01dc051c096814800e201d4034806a00c601dc06e80df01b2047c08d0118022e038809d0119019a0318062806801c6046c05b01240188029c06880cf0192020c05d00b0⟩, ⟨0x37afb52d646a6f3440f907603981c80e106803281900a9050026412609103e81c40c005802a812408e00a,28,0x1e00000a3801900e20218039808800b201fc0410027014203ac05a811a01a2033c05c810b01de04b402d006200b802e8058007b⟩, ⟨0x6f5c1f20eb07083201520a004c824c12207103001600aa047,43,0x164039807200e202b00a5007b00c401680498126022603b8096805c01d6037406f00df01b2047c08e808e011e046808c00b4022e038809d0119019a0318062806801c6046c05b012401a2033c05d00b0⟩, ⟨0x37ae0f907583841900a904981c40d006002c015406e010,30,0x210132026a052c0a48146019e047c08d0118004a045808b813301c404e808c80cd018c031403400e3023602d809200e400a6017005d00b0⟩, ⟨0x6f5f3a009804981c40d006102c012407000a,4,0x6a04d40190117⟩, ⟨0x1bd707c83ac1c20c8054824c0e206802c015406e010,57,0x22004600ac01d006f015800e4038813100e6016403d807900b4024c09300d60226041c08100f301dc04b40a6805f0298034405880cf01ca03ac06e80df01b2047c08d0118004a045808b813301c404e808c80cd018c031403400e3023602d809200e400a6017005d00b0⟩, ⟨0x3591a9bcd1073039416007603801b40c404882000c205802a8140092020,8,0x14600e408f0071007601fc01f8040⟩, ⟨0x1bd7074824c0b4037,84,0xec01fc04000b7007800e4027803e00740110021014f01ac041c08100f3020c03dc07700ed025a053402f806b019201f406e014e011a04a402980ad015c017007400ea0114036c08f811c026604e806680c6018a039003c01440116051409f80a7019e02e8058013e00d004ec0128116022e04a80710119023602d807080e001be037806e808e011e02d005a80b2016201f809200b3023404600718136⟩, ⟨0xdebeb235379d007082a414009304881c40d006102c012404200a,20,0x1e603b8098812d007201400a6803a0084010c06780e9023e046808b806b00be017005d00b0⟩, ⟨0xdeb83a412605a,86,0x11806f015800880158071007201cc098805900f601e402d0093024c03580898107020403cc077012d02600544068808d00be04a003580dc010601480a800780288022c0a28133027e029c09f0068027604e80128116022e0474071008e02380464047811f016a046c08d007e016c046009200e301b2038407000df01bc037406680c6018a04d8095008a016202cc05900b400b8033c05d00b001c8039407500eb⟩, ⟨0x37afaf6d646a6f3a00e807303901c20a904982440e4071030816009200a,30,0x4e811201f803c407800b9025a027c0688130011a0544094006b01d4047008b8133004c0390037011d011c02d005a811a014e033c05d00b0⟩, ⟨0x6f5f5ec0eb07403841900a904982440e2058,38,0x46814e02520148041815300f0050805880b2017402c0075011c0266038809d0119019a0318062802601c801b808e808e011e02d006e80de016a046808c006801c6046c05b0124⟩, ⟨0x1cc0e506782c00eb070031014009304882000fa06102c01540a0049,23,0x20001e0076007c01e40a780b3015c017006780df0230038c08b80e20232046c05b01240192037005d00b0⟩, ⟨0x1bd7075832015209304881c40b4058,84,0x2400040170120004201500a0814300f00554049809401a8035406000550182027004d80d6020003f00838102020c03dc07880f001dc03b4096809f029a0234029805f025001ac064805200fa03700aa00a70188017006780ba0160039c07400ea02a401f805980db016402c408f811c0266038809d0119019a0318062802601c801b808e808e011e02d006e80de016a046808c006801c6046c05b0124⟩, ⟨0xdeb83ac19009304881c40b4058,36,0x10c005c0230001003c0074007004b02680130092815600dc017005d00b001cc037406f00b50274046406680c6018a0474047008f0234046005a006801c6046c05b0124⟩, ⟨0x6d4b64612807303900d003801800a4010007,5,0x86002e011800f001d⟩, ⟨0x37ae0eb06402a012609103401940b0007,43,0x14806e001602780070046804600ae03a808e013301c40098072005102b004d0034013a009804940630119023602d806680c5023a02380478124016802d408d011801c6037806e80e6019e017005d00b0⟩, ⟨0x37ae1dc0e606601d60d0064031015009304881a00b0007,63,0x2ec0518139017201c0037808d015e02e0038813700340190024002c003e008400e0019002e02180ac804202b002c405980cf01cc039c07500dd01bc037c06c811c016a0474047008f0234046005a01170266038801300e40098017005d00b00268049403400e30274046408d80b60248033406300c5⟩, ⟨0x37ae0eb06402a0126091034019c0b0005,40,0x278023406e007c00a4012800680b401d4023c08e00b50234046009980e2004c039000e0051003a0030073004c0268049403400e30274046408d80b60248033406300c5019e017005d00b0⟩, ⟨0x37ae0f107583a01900a804982440d0058,88,0x17a049c0528140019201d003a80dc00cc04f0010001f011a004002b808602b602e0005804200a20074006000002b4035804c00960212041c081810a0210041007d00fe01e40434087010c021e031c09e80b1013202cc05900270142039807380ea01ba037806f80e001b2047005a811d011c023c08d01180168045c09980e2004c039005400cf0098017005d00b00268049403400e30274046408d80b60248033406300c5⟩, ⟨0x1bd707883ac1d00c8054024c122058,23,0x218027004d02b8049406280c6019a037406f00b502320474047008f0234046005a006801c6046c05b0124⟩, ⟨0x6f5f34419c05002601260580248110048005,16,0x14402f00118039000400cc004000b000a02b402e00cf017402c00720032⟩, ⟨0xdebebd81e20eb07402a412609103481940b0049,63,0x2dc05e007f0072017801980450036005403c012c002600040af0036012600c8093012d022603d8079010d021e0320069008d008e01940360087016202c805680b400b803ac06f80e0023e023c08e00b50234046007181170266038809d0119023602d809200cd018c031401300e40150033c05d00b0⟩, ⟨0x37afaf6d63867814009f04981d80b00490230098032007,18,0x520080004800b8008801500f004b000980b1013202c805700e4006c017005d00b0⟩, ⟨0x6f5f5ec0f107583a015209304881a40b0049,62,0x5f00c0019202f00418039006a00cc005800002c000f40978032025a040407c80f2021e0320069008d00ce01b40448049010c057c01380a100b8037406f00df01c0047005a811d011c023c08d011801c602d008b813301c404e808c811b016c049006680c6018a009807200a80188033c05d00b0⟩, ⟨0xdeb83c41d60e805c02601260910340160092005,43,0x30008080be021e034006480bc018e02040418039027a00d4019803d000a002c097803200b8039c06f80e00234046007181170266038809d0119023602d809200cd018c031401300e40150033c05d00b0⟩, ⟨0x3e017807883ac1d009304881a00b4049,29,0x128011a01f406900a90190037406f00df01c001f805980db016402c408e00b5023a0238047811a0230038c09200b40150033c05d00b0⟩, ⟨0x6f5c1d60c804982440b4058,68,0x14601bc01c80710066019000d801f002a04ac00c0078027a04b00098001006c058801900d6025a041c08180f2021a0438087816302c203100ae808b02ae04cc03400b10164017006780ba0160039007380ea02a4009806e80df01b201f805980b5011c023c08d011801c602d009d00cd018c031408b80e20232046c05b0124⟩, ⟨0x7001e20eb05e02e016e0b0050024c042019,19,0x30006800be010200f401a803400b8033c05d00b00234046007180e20232046c05b0124⟩, ⟨0xfe077038010007a03ac1ba0d906602f01700b7058029c140093,14,0x4180520108015406d00c0019c02c405980cf017402c006f80e1⟩, ⟨0xdeb83c41d60e806482a414009304881a00b0007,68,0x11a0160069009502cc027806b80a3016e00e4015002d0028059401b0032025a026805880ad0168017007200ea01ba023c08e00b502340460071811701c4046408d80b6024803c807600f60202040c082810e0212044c08680c20182026c0620097013803f4050009901bc031807d010f018e02ac05380cf017402c006f80e0⟩, ⟨0x33a024a08c0284122058,5,0x32025c02980130117⟩, ⟨0x37afaf6d63e7403f01c008003d01d00bc05c02dc1600a705002601260720340160040005,31,0x16003d0078011a00280300083019800f404a0052018602f80650055018002c405900b4019e0390075011f023802d401b0032022e017005d00b0⟩, ⟨0x6f5f5ec0f107583a01920a904982440d0058,62,0x4800580126023406980d2012a05a40b28036012e030406100320138026c0968111020203e807e80f2021c043c00000c702ce02ac04c8027014202d002e00ea01bc037c070011f011e047005a811a0230038c09d00cd018c031408b816801c4046408d80b60248039006200a7019e02e805800a0⟩, ⟨0x35edac70bc024c10007903881a00b0017,10,0x3c003100f401f002e80b10164017005d00b0⟩, ⟨0x37afaf6d63e6882020b704c024c0e40710340160040005,29,0x7b00f0001c018005a00a4024c06e00d401a202340b58028016202c805a00cf01c803a808f811c016a00d802e00ba016000200190095⟩, ⟨0x3649af6d6385e020209303881a00c0058,13,0x8d025203440290081010602d006780ba0160023c08e00b5⟩, ⟨0xdebec935edac7ce8040413009303881a00b0005,24,0x1a2037004680c902d605b0014003502da025405a00cf01c803a8047811c016a00d802e00ba016000200190117⟩, ⟨0x1b7d08003e81f20f207603a01b00b804e81d40e4055,7,0x44c088008c019601ec0488092⟩, ⟨0xdebedf734410007d03e41d80e806c02f01700a004981c80c205802a8110032005,17,0x11501ea023005b807900fe00a40b78039024402b405a005c017402c00040092⟩, ⟨0x1bd7d7b6b1f4dd9d013304001f40f907603a01920ba05802b81580a905002601260880390160040005,35,0x27408880fb01fe030005f003d02700028018007802e0036009180dc010602c4059011f023802d406200cf0050002000300040006039001b0032022e017005d00b0⟩, ⟨0x11284001f20e806c02c0152088,3,0x27408880fb⟩, ⟨0x1bd7cd1099c2000f907403841920a9050027c1300930488154040005,25,0x9006e01fc060805b0104030008580ff02e4021406c00aa015a02b806200a7014000c802900be0192033c05d00b0⟩, ⟨0xdeb84001f20eb054826012609102d0160040005,60,0x198044402b00c201fe00e001b80c00244048c03e8173017c01e001e8030005e03240290171015a02b80a900c5018c033406f80e100fc02cc06d80b20162047c047811a0230038c0b400c4014e033c050016400500020002000301c800d8019011701c4046408d80b60248017005d00b0⟩, ⟨0x6f5c1d60a904c024c12206802d0160040005,34,0xb58061011a05d001400e401d4047001b005c017402c00040032022e05b8045816a02c80548047008f016802d40710119023602d808d011801c601f80598124⟩, ⟨0x37ae0eb054826012609103401680b0005,50,0xb900ff01b0030004680be0252032402900bc0102020c01e8039006a00d0019817502dc0170075011c02d0039006200a7019e02e805800a0011605a80b2007e01660548047008f016802d408d011801c600c808b80e20232046c05b0124⟩, ⟨0x3649ac7ce804001f20e806482c01520a00498220042019,20,0x1fe03000b900be01b0032405e0081010600f401c8035006800cc02e01170188033c05d00b0⟩, ⟨0xd646a6c2f810007d03e41d80e807083241600a9050027412608803a01c80e203c,22,0x2c806200fe023005b8131022803d00b900d8015a02d002e011f023802d408d00920178033c05d00b0⟩, ⟨0xce808902c00e0050027412608003081600ae020,13,0x7f008202dc0a080f401f002b405e00cf0192037005d00b0⟩]
def os : List (Nat × Nat) := [(327,0x1bd7cd103e41d80e4070834019a0ca06402a414009904982440e806002c0154098044), (328,0xdebe7402000e106782e016e0b004c024c0e206802c012407000a), (329,0x1bd707c83ac1c20c8054828012609103881a00c005802a814408e038), (330,0x37afb52d646a6f3440f907603981c80e106803281900a9050026412609103e81c40c005802a812408e00a), (331,0x6f5c1f20eb07083201520a004c824c12207103001600aa047), (332,0x37ae0f907583841900a904981c40d006002c015406e010), (333,0x6f5f3a009804981c40d006102c012407000a), (334,0x1bd707c83ac1c20c8054824c0e206802c015406e010), (335,0x3591a9bcd1073039416007603801b40c404882000c205802a8140092020), (336,0x1bd7074824c0b4037), (337,0xdebeb235379d007082a414009304881c40d006102c012404200a), (338,0xdeb83a412605a), (339,0x37afaf6d646a6f3a00e807303901c20a904982440e4071030816009200a), (340,0x6f5f5ec0eb07403841900a904982440e2058), (341,0x1cc0e506782c00eb070031014009304882000fa06102c01540a0049), (342,0x1bd7075832015209304881c40b4058), (343,0xdeb83ac19009304881c40b4058), (344,0x6d4b64612807303900d003801800a4010007), (345,0x37ae0eb06402a012609103401940b0007), (346,0x37ae1dc0e606601d60d0064031015009304881a00b0007), (347,0x37ae0eb06402a0126091034019c0b0005), (348,0x37ae0f107583a01900a804982440d0058), (349,0x1bd707883ac1d00c8054024c122058), (350,0x6f5f34419c05002601260580248110048005), (351,0xdebebd81e20eb07402a412609103481940b0049), (352,0x37afaf6d63867814009f04981d80b00490230098032007), (353,0x6f5f5ec0f107583a015209304881a40b0049), (354,0xdeb83c41d60e805c02601260910340160092005), (355,0x3e017807883ac1d009304881a00b4049), (356,0x6f5c1d60c804982440b4058), (357,0x7001e20eb05e02e016e0b0050024c042019), (358,0xfe077038010007a03ac1ba0d906602f01700b7058029c140093), (359,0xdeb83c41d60e806482a414009304881a00b0007), (360,0x33a024a08c0284122058), (361,0x37afaf6d63e7403f01c008003d01d00bc05c02dc1600a705002601260720340160040005), (362,0x6f5f5ec0f107583a01920a904982440d0058), (363,0x35edac70bc024c10007903881a00b0017), (364,0x37afaf6d63e6882020b704c024c0e40710340160040005), (365,0x3649af6d6385e020209303881a00c0058), (366,0xdebec935edac7ce8040413009303881a00b0005), (367,0x1b7d08003e81f20f207603a01b00b804e81d40e4055), (368,0xdebedf734410007d03e41d80e806c02f01700a004981c80c205802a8110032005), (369,0x1bd7d7b6b1f4dd9d013304001f40f907603a01920ba05802b81580a905002601260880390160040005), (370,0x11284001f20e806c02c0152088), (371,0x1bd7cd1099c2000f907403841920a9050027c1300930488154040005), (372,0xdeb84001f20eb054826012609102d0160040005), (373,0x6f5c1d60a904c024c12206802d0160040005), (374,0x37ae0eb054826012609103401680b0005), (375,0x3649ac7ce804001f20e806482c01520a00498220042019), (376,0xd646a6c2f810007d03e41d80e807083241600a9050027412608803a01c80e203c), (377,0xce808902c00e0050027412608003081600ae020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 327 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1fe8f2c78a3c21d38e747303951ca0c7062630d1840c145d02d01668b2c5622aa1540a8853c28213f09a04682140eb86782a21500a7052028414009c04d021a10c08304141f80f707383941be0b205882b01540a3050827c10c07f03e012008803e01c00a400a003 else (if page<2 then 0x3d81e4cf1877a3ae1d6ceae73b3999c74dfa6f83711b68d9a6cc3639aacd526a734b9a50d2468d33f99b0ccc65432798d4c6863031698a8c506242f817a4bc85ae2d39670b3658e2bf95f4a8853229792f897a4bb25b11a88d044422090e48284112061028808401 else 0x599acad64ab11585abb15baad353aa9c54e0a6f53729b54d8a69533a9994c8a55529a94949ea4d52328e941a9ff4f1272d37a9914c625fd2f69784baa58d25c8e3470a37d1868c045e227912288d43f21d90e086e432a0f504c8104051ff4fe67ec3ee9f38f907ba)) else (if page<4 then 0x769bb29d7cebc75dbae1d58ea9753ba99d4aea37513a69d32e9874bba59d2ae8f7353975ca0e377033765b7edb26b835b5ad8d6a6b4b565a9ed3b67ab30d984cae63f31d18d8c6b634b1a18cac64631b11587ec2f615b07d830bfc5fb2fb97a8ba55c4adc56dab3e else (if page<5 then 0x93ec9e24ed274937c9b24d326292b495643120590147863c11588abc552267132895c49214d09f84c425211705882640ea0590267f83ec1f00f7b7b63daded2f677ad3d61e8ef457a23cede72f387983cb5e58f2b78abc35e10ef57783ba5dcaedd76cbb61daced5 else 0x4a4a51f28e946ca32515284))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 30, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3973 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 286) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg286 : ∀ k : Fin 2, 3973 ≤ seedRef (286+k.val) ∧ seedRef (286+k.val) < 4104 ∧ seedMask (286+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (286+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 286 ≤ i) (hi : i < 288) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg286 ⟨i-286,by omega⟩
  rw [show 286+(i-286)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 3973+(i-3973)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-3973) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg288 : ∀ k : Fin 9, 4104 ≤ seedRef (288+k.val) ∧ seedRef (288+k.val) < 4257 ∧ seedMask (288+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (288+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 288 ≤ i) (hi : i < 297) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg288 ⟨i-288,by omega⟩
  rw [show 288+(i-288)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg297 : ∀ k : Fin 1, 4257 ≤ seedRef (297+k.val) ∧ seedRef (297+k.val) < 4340 ∧ seedMask (297+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (297+k.val)-4257) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 297 ≤ i) (hi : i < 298) : 4257 ≤ seedRef (i) ∧ seedRef (i) < 4340 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4257) := by
  have h := origin3Pg297 ⟨i-297,by omega⟩
  rw [show 297+(i-297)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4257 ≤ i) (hi : i < 4340) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4257) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4257+(i-4257)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4257) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg298 : ∀ k : Fin 4, 4340 ≤ seedRef (298+k.val) ∧ seedRef (298+k.val) < 4414 ∧ seedMask (298+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (298+k.val)-4340) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 298 ≤ i) (hi : i < 302) : 4340 ≤ seedRef (i) ∧ seedRef (i) < 4414 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4340) := by
  have h := origin4Pg298 ⟨i-298,by omega⟩
  rw [show 298+(i-298)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4340 ≤ i) (hi : i < 4414) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4340) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4340+(i-4340)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4340) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg302 : ∀ k : Fin 3, 4414 ≤ seedRef (302+k.val) ∧ seedRef (302+k.val) < 4499 ∧ seedMask (302+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (302+k.val)-4414) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 302 ≤ i) (hi : i < 305) : 4414 ≤ seedRef (i) ∧ seedRef (i) < 4499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-4414) := by
  have h := origin5Pg302 ⟨i-302,by omega⟩
  rw [show 302+(i-302)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4414 ≤ i) (hi : i < 4499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-4414) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4414+(i-4414)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-4414) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg305 : ∀ k : Fin 5, 4570 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 4639 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (305+k.val)-4570) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 310) : 4570 ≤ seedRef (i) ∧ seedRef (i) < 4639 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-4570) := by
  have h := origin7Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4570 ≤ i) (hi : i < 4639) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh7) (i-4570) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 4570+(i-4570)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt7 (i-4570) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg310 : ∀ k : Fin 2, 4639 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 4701 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (310+k.val)-4639) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 312) : 4639 ≤ seedRef (i) ∧ seedRef (i) < 4701 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-4639) := by
  have h := origin8Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4639 ≤ i) (hi : i < 4701) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-4639) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 4639+(i-4639)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt8 (i-4639) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg312 : ∀ k : Fin 15, 4701 ≤ seedRef (312+k.val) ∧ seedRef (312+k.val) < 4755 ∧ seedMask (312+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (312+k.val)-4701) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 312 ≤ i) (hi : i < 327) : 4701 ≤ seedRef (i) ∧ seedRef (i) < 4755 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-4701) := by
  have h := origin9Pg312 ⟨i-312,by omega⟩
  rw [show 312+(i-312)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 4701 ≤ i) (hi : i < 4755) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) (i-4701) := by
  simpa only [show 4701+(i-4701)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt9 (i-4701) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4755, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs298 : i < 298
  · by_cases hs288 : i < 288
    · by_cases hs286 : i < 286
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs297 : i < 297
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
  · by_cases hs305 : i < 305
    · by_cases hs302 : i < 302
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs310 : i < 310
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs312 : i < 312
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
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State10]
  by_cases h : i<4755
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4755 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4755) hj
    change Sat f (wantedMask (i-4755))
    rw [q]
    exact outGood f good _ hj
