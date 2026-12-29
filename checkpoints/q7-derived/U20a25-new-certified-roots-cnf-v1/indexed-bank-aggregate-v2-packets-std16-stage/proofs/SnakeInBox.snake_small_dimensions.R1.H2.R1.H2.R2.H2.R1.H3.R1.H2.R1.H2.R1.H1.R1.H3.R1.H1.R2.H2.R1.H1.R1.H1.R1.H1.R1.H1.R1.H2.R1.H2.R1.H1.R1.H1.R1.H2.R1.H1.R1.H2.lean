import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x34012005, 0x54012005, 0xa404a005, 0x4a00ce04901c00dc052005, 0x4a00e20680248104052005, 0x5c012007, 0x9c012007, 0x2480a4012007, 0x1b807c02e007, 0x1b80a404e007, 0x11c04e007, 0x4a00d003801800a4048008, 0x4a00d003801800a404c008, 0x5200d0058028012408c008, 0x5a00b, 0x5e00b, 0x7600b, 0xd600b, 0x4700b803c010007402800c, 0x65d8120010, 0x126013, 0x6f5c1820b703c81d00d004101b80a4048014, 0x6f5c0e803c01c00c8048014, 0x1640aa015, 0x9b01d807c03801b80c804c016, 0x9b02d80ec03801b80c804c016, 0x1640ae017, 0x6688130018, 0xcd106701780a004d025011801c, 0x668813801c, 0x20808403e01d, 0x30810404201d, 0xa002000c204101f00e006001d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x2080fc07601f, 0x14003f81c408203c01c00dc052020, 0x37561f807c83601700b704081c408203c01c00dc060020, 0xa0020008203e01e00e0060020, 0x608204082021, 0x7081840b2021, 0x4a00d003801800a404c024, 0x4a00d006701b80c0052024, 0x6f5c0e806c0340194088024, 0xb4052025, 0x194052025, 0x66025, 0x7a025, 0xea025, 0x14a025, 0x1b80bc052027, 0x3380dc052027, 0x1bc05e027, 0x99c066027, 0x5b80fc06e027, 0x1bc0ce027, 0x99c0ee027, 0xd376744150028, 0x69b0150028, 0xbc04a010007903380dc060029, 0x1a6c02080e8062029, 0x388104062029, 0x104072029, 0x1a6ece880e805c02c, 0xd3600e805c02c, 0x3881b40ca02d, 0x15a02d, 0xd36010407a02e, 0x2080fc06e02f, 0x1bc07e02f, 0x15e02f, 0x1babcd1030417a06102080f8070030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00d0030, 0x34dc0a80388104074031, 0x60810407e031, 0x1a4005401c4082031, 0x608204082031, 0x3881b40a2031, 0x3881bc0da031, 0xec06e033, 0xfc076033, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0x3f810407e037, 0x3c81dc0ce037, 0x3f81dc0ce037, 0x3f81e40ee037, 0x99816e037, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903a01a00ae038, 0x5e010007903b01d00d0038, 0x3f810407e03b, 0xd603b, 0x3f81f40f603b, 0x17603b, 0x1f408203d, 0x60820408203d, 0x17a03d, 0x5f810007f03d01d80bc03e, 0x5f810007f03d01d80dc03e, 0x17e03f, 0x494040, 0x5f010007d03601940b8041, 0x4081c40c2041, 0x4081e40c2041, 0x2f007903b01c40ca041, 0x4081e40e2041, 0x4081f40e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x6082f4162041, 0x6082fc17a041, 0x80830417a041, 0x1640aa045, 0xd4e69b4190048, 0x6a68190048, 0x38814409a049, 0x38814409e049, 0x3881840a2049, 0x3081640aa049, 0x3c81640aa049, 0x3081640ae049, 0x3c81840b2049, 0xd646a6c19804c, 0x6b1819804c, 0x3e81c40da04d, 0xd646a6c19c04e, 0x3881bc0ce04f, 0x3f81c40de04f, 0x5c010007103701b00d0050, 0x7081840b2051, 0x1a2051, 0x6c901c009303001680ac054, 0x1b2204981680ac054, 0x35edac706b03500ac054, 0x3c81840b2055, 0x1d40b2055, 0x17c0b2057, 0x3c81840b2057, 0x1dc0b2057, 0xe6057, 0x7081840ba059, 0x1b2059, 0x3645af307003680c005a, 0xd926bdc1b405a, 0x2f808003e81e80d805c, 0x1ba05d, 0x1be05f, 0x1b24d638380126060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x998494060, 0xda76c840cc064, 0xda86c8c0cc064, 0xda76c841c8064, 0xda86c8c1c8064, 0xce065, 0x3e81c40da065, 0x1d40da065, 0x1e40ea065, 0x1ca065, 0xda76c841cc066, 0xda86c8c1cc066, 0x3f81c40de067, 0x1ce067, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0xda06b, 0xde06b, 0x69bb3a206b, 0x34d806b, 0x1da06d, 0x1de06f, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0xea073, 0xee073, 0xd926b1c126073, 0x1f40f2075, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0x6dfc1f0078, 0x1f2079, 0x3f40fc07d836817407a, 0x9281f607b, 0x6eac1f807c, 0x6eac1fc07e, 0x38c0e606b033818e086, 0x126087, 0x6401a00b0050024411c088, 0x19907903a81b00d0064831814e088, 0x7201b00d00648318188088, 0x648264122089, 0x49421d05f02e814009f04e025811c08a, 0x43a0ea06082f415c08a, 0x12608b, 0x56827412208d, 0x57827c12208f, 0x6782bc12208f, 0x608284132091, 0x788304162091, 0x708344192091, 0x70834419e091, 0x7883841a2091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x35e4093, 0x3640093, 0x6701b80bc0500274134094, 0x8841e80bc05c02c8148094, 0x6781bc0be050027c134096, 0xdb03d817c0b805b82c814c096, 0x304172099, 0x49609a, 0x30417a09d, 0x70837419a09d, 0x7e83841ba09d, 0x7f83841be09f, 0x22c07202b01500a5, 0x3b415a0a5, 0x3a41ca0a5, 0x3bc15e0a7, 0x3a41ce0a7, 0x30417a0ad, 0x7e83c41da0ad, 0x7f83c41de0af, 0x7c02000f1076039c1a00b0, 0x7c02000f107703b01a00b0, 0x4ce0b6, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01b00b8, 0x30417a0bb, 0x3f41820bd, 0x7f82000ff07b03b81bc0be, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x1c407203741980c5, 0x3a41ca0c5, 0x3a41ce0c7, 0x7c83a41ca0c9, 0x7c83a41ce0c9, 0x43a0f207883a81d20c9, 0x1b50d9183c41d20c9, 0x1b50d9183e41d20c9, 0x7e83841ba0cd, 0x7f83841be0cf, 0x4600fc07c03d41c80d4, 0x3ec0fe07c03dc1cc0d6, 0x9984940e0, 0x21d07903a81cc0e4, 0xda76c841cc0e4, 0x1ce0e5, 0x3b41d20e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x7c83c41d20e7, 0x3dc1d20e7, 0x6eab6460ea, 0x37ae11d, 0x37ae129, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x44219d, 0x43a19f, 0x43a1b7, 0x4421c5, 0x43a1c7, 0x4521c9, 0x4481e1, 0x4521f1, 0x43a1f7, 0x4581f9, 0x43a1fb, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x36f9b23, 0x36460f807501e00e406a, 0x6eab58e093, 0x37560fc04001cc0b8041, 0x6b241d4093, 0x4a00d003801800a404c005, 0xdd5e6881820bd030808002800c, 0x7e01fa0f907b03601820b8, 0x6d4b6460ea03901a80cc064, 0x364bb23, 0x5e010007903b01a00aa038, 0xbc01e40e8071034015c082038, 0x34d800b, 0x37afaf6d63824c0f20710340194060029, 0xd3702a00d6028, 0x6d81fe0f905c02dc14c093, 0x1babda86c8c4580e905c024c0f2075, 0x364409303c81680b2049, 0xda8024c0e605a, 0x36fdb2307c83c41d40e9, 0x2500ea04981a007003701800a4010004, 0x6eaf6a1b230db03a41700b704981e40ee037, 0x6bdb58e0f804981c80b2049, 0x4d80ec03b01c00dc04c016, 0xd91024c0e605a, 0xea073039012606b, 0x1bd7074824c0b4011, 0x5e00f20650308124082038, 0x2290db03d81d40b805b82b014c093, 0x67401e80ea05c02c014e0a404c824c122088, 0x36a5b2307903a81cc0e4, 0x37ae0ea07482a412605a, 0x1b50d9183a81d20c904981e00d405a, 0x6f5c1d40e904981680b2019, 0xdebed4b6a1ac70fc03e41d40e9072036017009303880c005200a, 0x37afac7d3666881d40e904981680b2057, 0x37afb23d3666881d40e904981680b2057, 0x4a01d409303881a00b205702480c005200a, 0x1bd7dd5e9b33440ea074824c0f007103001680b2057]
def ts : List Step := [⟨0x1bd7dd5e9b334426711608841d20b805402801260910400184060005,32,0x1e803c807480d40184007800f8018004401240228003007000d001b800d0290001006e00e00208048009100ab025e010001e006a01da037c02a80fc⟩, ⟨0x37afbabd3666884ce22c11083a41700a8050024c12208003b0184060016,22,0x230042003400b8018015a0056002c000016a00aa00580698120024202ac0a78040007801a807680df⟩, ⟨0x37ae26603b01a007003701800a402c007,7,0xc0015801b001601700900121⟩, ⟨0x1babd3606782800e1050024c10006f01800a404a020,18,0x7880ea0194009003000250084011c0348028005c00c406e813d008001a807680df⟩, ⟨0xdebeeaf4d99a207503a412607803881680b2057,60,0x106032404100f001de03a000f80140292000c0010045000200d8004002b001a05b4025804a00540220049811502d601b00b480dc023e04800910124015604b40980129025e04a806f009401ae005409d815d01d800740b20104029e010001e009100380598027806a01da037c0b1013e⟩, ⟨0x6f5f4d99a207503a412607803881680b2057,25,0x117021a043005800c4017805b807200e7016c024803c8168009e01a807680df027c00f00b1014f015604800a08166⟩, ⟨0x37afa6ccd103a81d209303881680b2057,70,0x67810b0212045808880f4013603a40838101019202f0058009e0058036402a80c1018400c804a809d00dc0538048016f01a001e40b4004f01c6037007000e401ce03980900125015604a4099012a026804b009a812b01bc025006b801502760574076001d02c8041009f00b6029e010001e016200d403b406f8092012205040b30167⟩, ⟨0x1babda708742f00ea07483901700b704981e40ae038,20,0x19401c807e805e01d6029408e80f60140045806e80e001c8039c035010401da037c0558131⟩, ⟨0xdd5ec8b53417807503a413209304881e40e006a02d01640ae038,46,0x6680d601a401d006580e9019e046c07a010a023005c405700d901f804380680095013a01e404801540198038c07100d301b80380073006a025404cc0948128026804b006f009401ae03b008200ed01be02f404900e4⟩, ⟨0x37afa6c03b01a00ce04101b80b8052016,9,0x2e0056010801f015a006a04800908040⟩, ⟨0x43a0ea074839419209303c01c80e006a,5,0xac0218043807200e7⟩, ⟨0x6f5f535a6c11088741d40e907282e012607803801640ae029,32,0x23402ec05700b0013c05cc02a809d00fe01e40ba004801a403a408d80f4014c034c06e00e001ce01a808200ed01be02ac05b0091003802f404900e4⟩, ⟨0xd916a6846022911088741e20ea074839017009304881680b2057,31,0x44c07480f301f003dc07d015f01b6041407e0095013a01fc03c811c021c036007080e301b80380073010401da037c098813601ec047408b00e4⟩, ⟨0x37afbabd3666881d40e904981680b2057,72,0x6800ac021003e00c4019c03980ca00d201100a900eb02be03f002a809d00fe032403c802f0294043404f00ac015c05d808e80f6015404580ba817201ba03800738120024a049c055812a025804b80988129027004b406f009401ae005409d815d01d800740b20104016c010001e016200d403b406f8091011e02f404900e4028205980b38170⟩, ⟨0x1bd7d3666881d40e904981680b2057,33,0x15402ea01e40bb010e017202f00bb817002ce05040b3009201c8039c094812a025804b806f009401ae005409d815d01d800740b2010401da037c01e0162⟩, ⟨0x3e017808003f01e20ec07502c015e09304881e40d005a02c8158092038,20,0x194016c07c805f01f601c406080db00aa0324045009d023c0530040007e02a801a807680df⟩, ⟨0x1ac70bc03f01d409303c81a80d006402d01640ac038,21,0x55013a0164046814d0296023003880c0012c03240a6014501ca038407180e200d403b406f80b2⟩, ⟨0x6a6843a1f00bc04001f80f107603a81d20b0057824c12207902d01640ac038,5,0x7902f2043807200ab⟩, ⟨0x22110e87c02f00ea074839417009304881e40e006a02d01640ac038,38,0x2a809d00b20534046809e00e2022c05700c9015a02f405e0155017202bc0bd814102f4034803a0076020203a408c811b01e8029806980dc01c00390073806a020803b406f80ab⟩, ⟨0x37afb2210e83a81d209303c81c00d406602d01640ac029,25,0x2f013c005c05700fc00aa043804e8079011a023800c80bd02820550045815b01ca0390073806a020803b406f80ab⟩, ⟨0xd91ea6843a17807b03a81d20b8053024c0f207203801a80cc038,28,0xe4032802f80fd02b003ac07e0055013a057803c80a5021c02c40a580ad017a037407000e400d4041007680df015604c4059011e⟩, ⟨0xdd586d81ec0b8053024c102079,13,0xeb01fa03f0065009d00e401b406e80e000d4041007680df⟩, ⟨0x36460ea03c81d40d4066,4,0x296029405f00b2⟩, ⟨0x37afa6ccd103a81d209303c81c00b4059,58,0x7d00db020a02dc04d002d011a01dc0460141005e03600bf014b015a02fc02f818002fe025808f014c02fa047407b00aa022c05f007080e301c4039009280ab025404c409481360258037804a00d7002a04ec0ae80ec003a059008200b2016c010001e016200d403b406f8178⟩, ⟨0xd9183c81d40e903c01c80e006a,4,0x2ac051005680bd⟩, ⟨0xd9183a81d209303c01c00d405a,10,0xb0811a0238031405780b102aa060807200b2⟩, ⟨0x43a0f907903c41d40e9,3,0x45808e011a⟩, ⟨0x22110e87c02000f107503a41cc0d005c02dc160093,25,0x11401d603d407c80d200ea03ec0748119023603d008b00e201a6037006e80e000d4041007680df026204dc0c200e4⟩, ⟨0x37afa6ccd103c41d40e904981c00b4059,52,0x5a00bc05b80a001f404600c280b00176061006d810501f8025404e807d00f2043806c00e301c8039c07300ab025204a809b012c01bc025006b801502760574076001d02c8041007680df007805880ad814101ca01dc047008b0306060405b0178⟩, ⟨0x37afbabda76a6b4d81f807c83a41ce0b804981640aa029,28,0x7c00ac029803700aa006004e806400fa0324017807902940280086811d0230039c082012001560250020006a01da037c00c808e⟩, ⟨0x1bd7d3666881d40e904981c00b4059,71,0x354068802400140000002817300aa030c04e804801fe01f4069007500ec0400077007901d205d008d80f4014e04580c380bc015c02e40560186017a0504045815b01ca060c0c0801601a6037006e80e001c8039c09000ab025204a809c012d01bc025006b801502760574076001d02c8041009e80b6029e010001e016200d403b406f8178⟩, ⟨0x2500ea04981c40d004901b80c005200a,10,0x481570000001800b00d3008001a807680df⟩, ⟨0xdebe7404ce19e07e03e41ee0ea064028012607103501a00c803c01800a403a00a,30,0x1180990040015c0a5802600b001c006000ca019205300a280e5028201e40c480fe01f8015406e81040240048809380b2008001a807680df⟩, ⟨0x1bd7d63e9b033c0fc075038414009304001bc0d006402e00c0052020,15,0xe4015814b02da05180a280e50240048805900b6008001a807680df⟩, ⟨0x37afa6ccd103e41d40e9072824c0b4059,66,0xb6800d023c0024045800000fa001803c81410316012c0440093004201b008a809d031403fc00f8076020203b803300e90218046c07a00a6002c034c06e00e00240048809200ab025404c00948138025a037804a00d7002a04ec0ae80ec003a0590082013d016c053c020003c02f0013c0c4006a01da037c0b1013e⟩, ⟨0x6f5f4d82660cf03a814009303881a00b405902b0124060029,24,0x2da003408f00090116000003e8006002c034c0900122029e0100015004b01100454092006c013a01a807680df⟩, ⟨0xdebe9b04cc19e07e03a81900a004981c40d005a02c8158060029,19,0x28c064818b028a050403c818d009601280150088012601b008a809d00d403b406f8124⟩, ⟨0x1bd7d3666881f20ea074824c0b4059,45,0xbd018002c40a6016501ca050403c818900aa06380a5010d023a04580c600e4024002ac0980129027004b406f009401ae005409d815d01d800740b20104029e00f005900b602f0013c0c4006a01da037c0b1013e⟩, ⟨0x6b1c4ce1b60bc03e01d40e905c024c0e206a02d01640ac038,21,0x5d02b002c40470144017a023006000960298051407280e101c60388072006a01da037c02a80fc⟩, ⟨0x364626711606d82f00f807503a417009303901c40d4038,15,0x17c0a9815800de02c40a200bd01c801a807680df0156015407e011e⟩, ⟨0x2f00f8075024c0e607103501a00b4038,10,0x2f806f018a02c40aa80bf017c01a807680df⟩, ⟨0x37afa6ccd1099c1d40e904981e40b4059,74,0x6580f6019c0448075809c01fa042006500bc0160027806c805b018600bc04a805f002e023401e806f0198038c07100dd01c0039007380e6026604d409580fc01a001e40a0819003120154027813e029e048000c808e011606440c900ab031e0620020003c02c401a805b0131025204b406f009401ae005409d815d01d800740b2010401da037c0928178⟩, ⟨0xdd5ed3b3a026711086d82500ea074826412609104401dc060029,28,0x2c003ac03a00fd01d2032808d805a014002780178033005600e806180dc01ba038007380ab01d80410020006a01da037c02a80fc⟩, ⟨0xce8088436c0f607503a41ca0b704c824c122088,15,0x580075807400ea03a408d80f401b80374070006a01d8041007680df⟩, ⟨0x37afa6c13381d00d004101800a4048014,8,0x8a006001a0037005604800200055⟩, ⟨0x1bd7d3666884ce0ea074824c0b4059,64,0x8c00680b98007001002780ab8000005e00100180196032802c005d80c40326023800c808b0322034003c81410320062402a801601a603900738120024204a809681310252037804a00d7002a04ec0ae80ec003a0590082013d029e05e0027813e0324063c0c400400078058803500ed01be02d80558125⟩, ⟨0xdd503e01d409303081680b2056,5,0x8d0116031008f00e7⟩, ⟨0x3e01d409303901a80cc06403081680b2056,9,0xbb011a02c0045809e0296039007380b2⟩, ⟨0xdebe9b33440ea074824c0b4059,56,0xa8010800c00280006010c05200450002066401b000800720034015816d0330012c025002a011001b008a809d032e06480c7804f031005e0020003c029e02d809f006a02400488092012501560588098012901bc025006b801502760574076001d02c8041007680df⟩, ⟨0x35edac704981e40c2059,5,0x8c011a024007080e2⟩, ⟨0xdd5ed436461f807c83a41b00c105c01c40da066,6,0xa500c9023a028c054009f⟩, ⟨0x35edac704981840b2049,5,0x8c00fa01fc07080e2⟩, ⟨0x6bdb4da0ea074824c0c2059,19,0x570058810d0218044003c019d0176066c0a10147028602f4060014c01ca050409f80e4⟩, ⟨0x358e0f907503a4192093,10,0xae00b1021a043008800bd0180053007280e4⟩, ⟨0x6f5f58e26711608741d40e906482e0150093,29,0x4c009a01bc05a00b300c202ec0c8819f017404380920125015605000a101470262050c05e80c002980394072005600aa01a807680df⟩, ⟨0x12807502a012607103581a0092037,11,0x62402681510026018403500ed01be05000a10147⟩, ⟨0x3757b50d91e7402e00f907503a41b00b704c824c12208804001c40a0030,21,0xfe032a032805080a901440670025004b015604a80988129027004b406f00d701d8041007680df⟩, ⟨0x6eac4941f807c83601700b704081c406e030,6,0x13802900ca041002b006a⟩, ⟨0x6eaf6a1b23d646a6c3fc1f80b803e41d20e106c03041700b704001c40a0030,14,0x89010201fa03f804200ca010a02a40ce00b80094012c0558106⟩, ⟨0xdebeeaf6a1b23d646a6c4941fe0fc07801f20e907083601700a00388180092030,29,0x6b0338027c02b80580194032408901110132026004200810138026c03d807a011206900d1806a02480498093805501f802740830104⟩, ⟨0xdd5eb235361e00be04001c20d805002000e20600288124076031,15,0x18804b80ca0192044808880980108020404e009b00a201ec03d0089⟩, ⟨0x3757b50d91eb2353624a0fc07802f80f907483841b00b8050024410007f03881bc0d8060,15,0x1ac06480980294026c08e80da0150027c04200a9010c01a80830104⟩, ⟨0x1bd7da86b235361fe0fd07e03c00f907483601740b8050024c12208003881b00c0050,25,0xc70190052808180fd01fc03280d380b8010e038c09201260156051407e009d020c02680a600e50282041007680df⟩, ⟨0x6f5f3440ea074824c0b4059,77,0x6800c4032806480fe0186040407f80e9023603d005080a200a406700d401a600c601340270050034a02c40d080ba020c05580ac8078034003f002a809a013a067805e80c0012c05300a280e5028204fc0cd0135027004e809c812b025a04a809480de01ae03b000e80150276038c06e00e001c801a808200ed01be04800930127015605740a00142028e058804a0164⟩, ⟨0xd7b69b41d40e904981c00d4059,16,0xf0056408780c6015a06080a10147016202f4060014c01ca050409f80e4⟩, ⟨0x37afb50d7b6b1c12607903881a006e029,11,0x27c0a8003d00de048009280e5007e01a807680df⟩, ⟨0x37ae0ea074824c0b4059,37,0x4100220040009018900f0058c0d5803f03540154058809d017a06780600096029803940a0813f016a00ec09e813c0352038c072006a01da037c09000ab028005080a38162⟩, ⟨0x69bb3a200b,4,0x8200440080012⟩, ⟨0x37af9d107502a01260710340160092030,21,0xf001801f0007009d001201540008189035a0018020003b00d403b406f8120024605000a10147⟩, ⟨0x1bd703401600a004901c00c0052007,6,0x6000f001c00240900123⟩, ⟨0x1b50d9184a00de06801c00c0052008,5,0x9f005e00e4006800e⟩]
def os : List (Nat × Nat) := [(362,0x1bd7dd5e9b334426711608841d20b805402801260910400184060005), (363,0x37afbabd3666884ce22c11083a41700a8050024c12208003b0184060016), (364,0x37ae26603b01a007003701800a402c007), (365,0x1babd3606782800e1050024c10006f01800a404a020), (366,0xdebeeaf4d99a207503a412607803881680b2057), (367,0x6f5f4d99a207503a412607803881680b2057), (368,0x37afa6ccd103a81d209303881680b2057), (369,0x1babda708742f00ea07483901700b704981e40ae038), (370,0xdd5ec8b53417807503a413209304881e40e006a02d01640ae038), (371,0x37afa6c03b01a00ce04101b80b8052016), (372,0x43a0ea074839419209303c01c80e006a), (373,0x6f5f535a6c11088741d40e907282e012607803801640ae029), (374,0xd916a6846022911088741e20ea074839017009304881680b2057), (375,0x37afbabd3666881d40e904981680b2057), (376,0x1bd7d3666881d40e904981680b2057), (377,0x3e017808003f01e20ec07502c015e09304881e40d005a02c8158092038), (378,0x1ac70bc03f01d409303c81a80d006402d01640ac038), (379,0x6a6843a1f00bc04001f80f107603a81d20b0057824c12207902d01640ac038), (380,0x22110e87c02f00ea074839417009304881e40e006a02d01640ac038), (381,0x37afb2210e83a81d209303c81c00d406602d01640ac029), (382,0xd91ea6843a17807b03a81d20b8053024c0f207203801a80cc038), (383,0xdd586d81ec0b8053024c102079), (384,0x36460ea03c81d40d4066), (385,0x37afa6ccd103a81d209303c81c00b4059), (386,0xd9183c81d40e903c01c80e006a), (387,0xd9183a81d209303c01c00d405a), (388,0x43a0f907903c41d40e9), (389,0x22110e87c02000f107503a41cc0d005c02dc160093), (390,0x37afa6ccd103c41d40e904981c00b4059), (391,0x37afbabda76a6b4d81f807c83a41ce0b804981640aa029), (392,0x1bd7d3666881d40e904981c00b4059), (393,0x2500ea04981c40d004901b80c005200a), (394,0xdebe7404ce19e07e03e41ee0ea064028012607103501a00c803c01800a403a00a), (395,0x1bd7d63e9b033c0fc075038414009304001bc0d006402e00c0052020), (396,0x37afa6ccd103e41d40e9072824c0b4059), (397,0x6f5f4d82660cf03a814009303881a00b405902b0124060029), (398,0xdebe9b04cc19e07e03a81900a004981c40d005a02c8158060029), (399,0x1bd7d3666881f20ea074824c0b4059), (400,0x6b1c4ce1b60bc03e01d40e905c024c0e206a02d01640ac038), (401,0x364626711606d82f00f807503a417009303901c40d4038), (402,0x2f00f8075024c0e607103501a00b4038), (403,0x37afa6ccd1099c1d40e904981e40b4059), (404,0xdd5ed3b3a026711086d82500ea074826412609104401dc060029), (405,0xce8088436c0f607503a41ca0b704c824c122088), (406,0x37afa6c13381d00d004101800a4048014), (407,0x1bd7d3666884ce0ea074824c0b4059), (408,0xdd503e01d409303081680b2056), (409,0x3e01d409303901a80cc06403081680b2056), (410,0xdebe9b33440ea074824c0b4059), (411,0x35edac704981e40c2059), (412,0xdd5ed436461f807c83a41b00c105c01c40da066), (413,0x35edac704981840b2049), (414,0x6bdb4da0ea074824c0c2059), (415,0x358e0f907503a4192093), (416,0x6f5f58e26711608741d40e906482e0150093), (417,0x12807502a012607103581a0092037), (418,0x3757b50d91e7402e00f907503a41b00b704c824c12208804001c40a0030), (419,0x6eac4941f807c83601700b704081c406e030), (420,0x6eaf6a1b23d646a6c3fc1f80b803e41d20e106c03041700b704001c40a0030), (421,0xdebeeaf6a1b23d646a6c4941fe0fc07801f20e907083601700a00388180092030), (422,0xdd5eb235361e00be04001c20d805002000e20600288124076031), (423,0x3757b50d91eb2353624a0fc07802f80f907483841b00b8050024410007f03881bc0d8060), (424,0x1bd7da86b235361fe0fd07e03c00f907483601740b8050024c12208003881b00c0050), (425,0x6f5f3440ea074824c0b4059), (426,0xd7b69b41d40e904981c00d4059), (427,0x37afb50d7b6b1c12607903881a006e029), (428,0x37ae0ea074824c0b4059), (429,0x69bb3a200b), (430,0x37af9d107502a01260710340160092030), (431,0x1bd703401600a004901c00c0052007), (432,0x1b50d9184a00de06801c00c0052008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 362 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x25b12d495e4a625211b48d246523191748aa452222911087e43d21c90dc86442721310748283ee1f58f987a43c51e10e7c73a3991cc0e4c60a2e615e8aec55e29414689f846819e0c8063831a18c0a8852028410a08283f41d20e807282b01540a302100f800a003 else (if page<2 then 0x34f9a70d3669734a1a48d1e68d331991cc8c64131c98e0c6e63531a18c8c5c62d3151890c0a5fa2fc17c0bd45e92ef1750ba65cd2d916a8b4a5a22c91640b1e5842c115fcafa5632af1530a8c5442a19504a7253629a14c8a5e52c2911478a1e50627f934099e4bb else 0x43e21ed0ec87543821950c886342fa1650ae84d4262129092848422210d07e83e41ea0b905081d40e2059028811408202500a804400a000fba7cf3e71f20f747b03d19e4cf167893bf1dd4eda76b3b51d4cea473b39b1cd0e6672238f1c40e1c6fd3711b3cd9a6a2)) else (if page<4 then 0x617309d83ec185fcafd57debd55e4ae2d70cb6f5b52d85672b1b58aac455d8ad35512a794eea75539a9c94e0a6f53729b54d8a6b534a99d4cca6452ca95d4a4a4d51c28414189e14dea6e135498d4be25e52ce92e47223011788ab44fa27913689944a224511a87e else (if page<5 then 0x7b3bd95ec0f5a7ac3d25e7af3b798bcb9e2aee676ebb61d8aea77513a69d32e9874bba59d2ae8d738b9a9cbae5070337cdbccdd96dfb59dab0d576a73535a98d4b6a43509a76d0867e33859a2cb965bb2d5968cb264db21d8fec6763331958c8c63629313988ec39 else 0x23251908c7c6323111878bfc5ca2d114b8a044ee249120887c3c61d70e086cc34e16d0ac855426210d08383f41e20e506b82e413a0990118003fd1fe0fed7bdbdb1ed6f69))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 4, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 3973 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 324) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3973 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg324 : ∀ k : Fin 4, 3973 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 4104 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (324+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 328) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 3973+(i-3973)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt1 (i-3973) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg328 : ∀ k : Fin 11, 4104 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 4257 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (328+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 339) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg339 : ∀ k : Fin 8, 4257 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 4340 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (339+k.val)-4257) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 347) : 4257 ≤ seedRef (i) ∧ seedRef (i) < 4340 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4257) := by
  have h := origin3Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4257 ≤ i) (hi : i < 4340) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4257) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4257+(i-4257)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4257) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg347 : ∀ k : Fin 4, 4340 ≤ seedRef (347+k.val) ∧ seedRef (347+k.val) < 4414 ∧ seedMask (347+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (347+k.val)-4340) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 347 ≤ i) (hi : i < 351) : 4340 ≤ seedRef (i) ∧ seedRef (i) < 4414 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4340) := by
  have h := origin4Pg347 ⟨i-347,by omega⟩
  rw [show 347+(i-347)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4340 ≤ i) (hi : i < 4414) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4340) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4340+(i-4340)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4340) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg351 : ∀ k : Fin 11, 4414 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 4499 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (351+k.val)-4414) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 362) : 4414 ≤ seedRef (i) ∧ seedRef (i) < 4499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-4414) := by
  have h := origin5Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4414 ≤ i) (hi : i < 4499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-4414) := by
  simpa only [show 4414+(i-4414)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-4414) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4499, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs339 : i < 339
  · by_cases hs324 : i < 324
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs328 : i < 328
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
  · by_cases hs347 : i < 347
    · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin3Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs351 : i < 351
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 71 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 7, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<71) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<71) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State6]
  by_cases h : i<4499
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4499 < 71 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4499) hj
    change Sat f (wantedMask (i-4499))
    rw [q]
    exact outGood f good _ hj
