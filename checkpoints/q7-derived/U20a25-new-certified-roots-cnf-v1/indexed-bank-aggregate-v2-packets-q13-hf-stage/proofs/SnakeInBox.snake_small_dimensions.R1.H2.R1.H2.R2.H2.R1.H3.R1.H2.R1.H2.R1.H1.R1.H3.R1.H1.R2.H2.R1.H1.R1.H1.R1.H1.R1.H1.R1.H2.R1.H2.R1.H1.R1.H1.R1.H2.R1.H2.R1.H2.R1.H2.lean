import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x6f5c0e8038016809000c004, 0x34012005, 0x54012005, 0x248064012005, 0x114012005, 0xdeb81f40ca03c01c00c8028005, 0x15402a005, 0x1bd705b816007003701800a4032005, 0x5200d00550248118032005, 0xa404a005, 0x4a00e20680248104052005, 0x26812408a005, 0x2a812408a005, 0x37ae07d0388194092005, 0x19806c033016809c024006, 0x3c012007, 0x5c012007, 0x248064012007, 0x9c012007, 0x1b807c02e007, 0x2b80dc02e007, 0x1b80a404e007, 0x3380a404e007, 0x27812408e007, 0x2b812408e007, 0x4a00d003801800a4048008, 0x4a00d003801800a404c008, 0x5200d00580248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x112009, 0x5a00b, 0x4700b803c010007402800c, 0x6f5c0d803c01800b404800c, 0x11a00d, 0x4780bc03e010007c02c00e, 0xce8047813c05e01f008002c00e, 0xa703380dc05e028013c08c00e, 0x11e00f, 0x65d8120010, 0x126013, 0x6f5c0e803c01c00c8048014, 0x6f5c0e805c02c0154088014, 0x1640aa015, 0x9b02d80ec03e01c00dc04c016, 0x6f5c0ec05e02c015c08c016, 0x2b80dc03e017, 0x15c08e017, 0x1640ae017, 0x6688130018, 0x20808403a019, 0xce80184042019, 0x104072019, 0x2c8154092019, 0x2c815c092019, 0x3c81640aa019, 0x3c81640ae019, 0x668813801c, 0x20808403e01d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x30810404201f, 0x2080fc06e01f, 0x30817c0ae01f, 0xa0020008203e01e00e0060020, 0xb0038010006102f01600a0020, 0x608104062021, 0x60810407e021, 0x7081840a2021, 0x7081840b2021, 0x4a00d003801800a404c024, 0x4a00d006701b80c0052024, 0x6f5c0e806c0340194088024, 0xb4052025, 0x194052025, 0x66025, 0xea025, 0x14a025, 0x3380bc052027, 0x34819fd07582d8052027, 0x99c066027, 0x1bc0ce027, 0x99c0ee027, 0x14e027, 0x388104062029, 0x104072029, 0x67f015802c, 0x5e02d, 0x7602d, 0x10407a02d, 0x3881b40ca02d, 0x3e81c40da02d, 0x34859fd05b02b806c02e, 0xd2067f415c02e, 0x1babcd1030417a06102080f8070030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00d0030, 0x608204082031, 0xec06e033, 0xfc076033, 0x7a033, 0xea033, 0xdb02f81700b7059029812c036, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0x3b819c0ae037, 0x3f81dc0ae037, 0x99816e037, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0xd37690417403a, 0x10407a03b, 0x5f010007d03a01b00b803c, 0x1f408203d, 0x17e03f, 0x494040, 0x5f010007d03601940b8041, 0x4081c40c2041, 0x4081f40e2041, 0x6082fc17a041, 0x5200d0058028012408c044, 0xa401c40d005802b813c092044, 0x2a8134092045, 0x328134092045, 0x1b40ca045, 0x18a045, 0x2b813c092047, 0x33815c092047, 0x1640ae047, 0xd4e69b4190048, 0x38814409a049, 0x30814409e049, 0x38814409e049, 0x3881840a2049, 0xe603b01a00cd065031011804c, 0xe603b01b80d0066832818804c, 0xd646a6c19804c, 0x3e81c40da04d, 0xe703b81bc0d0067832818c04e, 0xd646a6c19c04e, 0x3f81c40de04f, 0x5c010007103701b00d0050, 0x1a2051, 0x35edac706b03500ac054, 0x1740b2055, 0x1d40b2055, 0x1e40ea055, 0x1f40ea055, 0x17c0b2057, 0x3c81dc0ce057, 0x2f008003c81d80d0058, 0x1b2059, 0x3649af507003680c005a, 0xd926bdc1b405a, 0x1ba05d, 0x1be05f, 0x1b24d638380126060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x998494060, 0x99c1c2061, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x1e40ea065, 0x1f40ea065, 0x1d2069, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0x6dfc1e4072, 0xd926b1c126073, 0x1ea075, 0x1ee077, 0x6eac1f807c, 0x6eac1fc07e, 0x3100c80540260112086, 0x31c0ce057027811e086, 0x34c0e605702a014e086, 0x34c0e605b02b814e086, 0x38c0e606b032018e086, 0x126087, 0x6401a00b00500244118088, 0x6401a00b0050024411c088, 0x6601700a004c8258128088, 0x6a01700b00548298148088, 0x548264122089, 0x12608b, 0x66827412208d, 0x67827c12208f, 0xce80284132091, 0x708304142091, 0x6082c4152091, 0x788304162091, 0x3e00f10758384182091, 0x70834419a091, 0x78834419a091, 0x70834419e091, 0x78834419e091, 0x7883841a2091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x136093, 0x166093, 0x1aa093, 0x1ae093, 0x1b6093, 0x1e6093, 0x6c8b58e093, 0x6c93592093, 0x8841e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x304172099, 0x7c83841b2099, 0x49609a, 0x70837419a09d, 0x6082fc16e09f, 0x70837c19e09f, 0x7f83841be09f, 0xe004001820be05e02e01600a0, 0x22107202b01500a5, 0x22907202b01500a5, 0x23107202b01500a5, 0x17a0a5, 0x1ea0a5, 0x7a01f00e907303901900a8, 0x7a01f00f007483981c80a8, 0x3041720a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x4ce0b6, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01b00b8, 0x3e41820b9, 0x1d60bb, 0x7f02000fd07d03d01d80bc, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083e41e20c1, 0x8083f41f20c1, 0x1c407203501900c5, 0x7c83c41d20c9, 0x1d60cb, 0x7f83841be0cf, 0xd7a6b1c1ac0d4, 0x7c83d41d20d9, 0x7c83dc1d20d9, 0x9984940e0, 0x1d60e5, 0x1d60e7, 0x7c83dc1ea0e9, 0x1da0eb, 0x1de0eb, 0x1f60eb, 0x69bb3a20eb, 0x34d80eb, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x37ae129, 0x37ae137, 0x37ae141, 0x37ae149, 0x37ae14f, 0x37ae161, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x462189, 0x43a18f, 0x452191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x44219d, 0x43a19f, 0x43a1a7, 0x4621a7, 0x4521a9, 0x43a1b7, 0x4401b7, 0x4621b7, 0x4581c1, 0x4421c5, 0x43a1c7, 0x4381cd, 0x4421cd, 0x43a1cf, 0x4481e1, 0x44a1e9, 0x4521e9, 0x4481f1, 0x4521f1, 0x4601f1, 0x4581f9, 0x4421fd, 0x4501fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x36f9b23, 0x36fdb53, 0x6eab58e093, 0x1a4005b02b8158036, 0xdeb81d80e2068033813c092026, 0xfc076037, 0xa401c40d0058026812408c005, 0x5200d0058028012408c005, 0x1bd703e81c40d006502080e0064005, 0x364a0eb, 0x6601c20c905c0280132093, 0x34dc0ba05702b0150028, 0x3f810007e83e41d60c1, 0x6d4b5edac70bc03981c809303c81a00c2049, 0x1bd7d7b6b1f3a00fa07883b81d80e105c02dc16009303c81a00b0037, 0x1af6d6385e012607903881a00b0037, 0x6bdb58e0f804981c80b2049, 0x3649af6d63e6882f00fa07703b01d20e60720324152093, 0x1af6d63e6883300b804982200b2049, 0x1bd7074824c0b4011, 0xcd106602900b8050024c0d005802b8140092007, 0x4600b004901c006402c005, 0x12504600b005502480e0032007, 0x3300a90500264126091, 0x334411804c024c0b004901c00dc04000a, 0xcd1046013009302c012403e00a, 0x37af9a204c024c0d0058028012404000a, 0x930148064014009, 0x37ae24a04001c40d006702c80c0052005, 0x35edac704981e40c2059, 0x35edac704981840b2049, 0x3757ac8d4d86701c20a004e824c0e206d, 0x4a00d006501c00c0052026, 0xce8046014209302c012402000a, 0x9302480a4014009, 0x6f5f34409804981c40d005802480e004000a, 0x1bd707503a412605a, 0x12505e00f2074034019c0b0038, 0xdd589281f20eb07482040e2030, 0x2000fd07c83ac148093, 0x1a6ecfe82e815c00b, 0x1bd7dd5e7404ce0f907302b815009304881a00ce03201800a4014007, 0x6f5f7562660ff04001f40ee034019c07003701900c0052007, 0x34dd9fd05d02d815c036]
def ts : List Step := [⟨0xdebeeaf647a6ece803e81dc0e907303901920ba05702b015009304881c80b0025,57,0xd7020c01f4035006902da05b005b013a024a04a008f011d017800cc0ae802001f0030c00e0103003005ac000816a00ac02b007e80f3015a059c02c00a700960130005804d009e013805c80cc019a034007b810f022c02ac0a10143015c035009e0057029a01e406e00cf⟩, ⟨0x37af9fd07582dc1500a6050024c06c0320170090012006,39,0x1f403480d701c404a0058011e023a00ac05e00750066001003a015d0002017c0b500cc019a0340082013c0214015c0a680ec027e050406b014b01e803ac03c802001de03dc06e00cf⟩, ⟨0x1bd707582dc1500a6050024c06c0320170090012006,39,0x1f406b806901c404a008f011d016002f0015803300080574000805b004201600b780cc019a0340082013c0214015c0a680ec027e050406b014b01e803ac03c802001de03dc06e00cf⟩, ⟨0x37ae0eb07483841920b705402801260670308160060024,61,0xb200ba053802c013800be04a403a006900cc01e0021004600c6018803d80ac01f003f4056816700d0019c0b800ef019a034007b8111022a04580a2014201aa02b80578140027c042c06a00550028006c024805000a6012008780ab00ae0534076013f028203580a580f401d601e406e00cf⟩, ⟨0x1bd707583a41c20c905402801260670308160060024,24,0xb4016003a005e028a05c40280049027a012008780ab00ae0534076013f028203580a580f401d601e406e00cf⟩, ⟨0x34dc0ba05b02b8158036,5,0x5a00b001d00b68145⟩, ⟨0x6f5c1d60a8050024c0cc036016809c048009,14,0xb8001000b200a802a801402e604fc0a080d6029603d007600eb⟩, ⟨0xdeb83ac1d20e1054024c12206601b009c048009,44,0x20c035c074007d018c01a80348135026603880940120023c047405e003302ba05a802c017401de05cc06600cd01a001e40820105027804280a680ec027e050406b014b01e803ac06180f701b8033c0100055⟩, ⟨0x6f5f3fa0eb07082d8140093032818406e030014809c048009,44,0x1ea03e409c00b001640478030002b000e02f006d014700ca01d4019800400e80574000805102d4033006680f701d803d008381090288050009f010b0278042809f814101ac052c02b807901b8033c0100014⟩, ⟨0x37ae26607583a41920a804982440b0030,60,0x18c04d4056012000b802f006d00230066000c0ae800100b6008402c017600e205d4053817200280080024001b0198033408780ab028602b806a013c00ae053403c816e021404fc0a080d6015e052c0a200d5028004f808581090210041408200f401d803ac05280c3020603dc06e00cf⟩, ⟨0xd7b6b1c2f00e907303901920930390160062029,25,0x9b014e02540548098013801cc05680fd0158015803200d101a403dc055814201aa050c05700d400ae01e406e00cf⟩, ⟨0x5e00f207603401940b0038,2,0x548072⟩, ⟨0xfd07c83ac150093,10,0x71813902d2053807d80f701b8033c0758104⟩, ⟨0xdebebd81d60e9064824c122058,58,0x2c016a000400000a500aa016405e805600fd015a05e4053804900a401b002a001402ee012000d817802dc00a805f810f015605100a100d5028602b805780d400ae05340a98108021204f00850140027c042c083810502080458076013f028203580a580f401d601e406e00cf⟩, ⟨0x6f5f4dc0ba05702b012607d03881a00ca029,20,0xb005a80010000000c0050025001b015002a80260162005402fc087805700ac01e406e00cf⟩, ⟨0x1a6e05d02b815800b,3,0x1600b50021⟩, ⟨0x1bd707c83ac1d20c9054024c122059,72,0xd205cc03c016c016c010809d0125025003e0023811d0206029405e00c202d600cc026815d0040012000e001800020578053817c00ee05a002b00b2015805e807e80f30172033006680d001ee043c08880ab02080414084010901aa05100a180ae015e050009f010b01a804f0085017d00ae0534076013f028203580a580f401d601e406e00cf⟩, ⟨0x11483e01d60e90708304150091,6,0x6300e8026a04cc0820105⟩, ⟨0x6f5f5ec0eb0748324126091,41,0x95007200e8019814c024005fc07780c301dc0288052815f015a05f80bd815301a2034806a00f701b8033c08b0104020a041c0840109015e050806a8140027c042c09e010a027e050406b014b⟩, ⟨0x1af60bc03e01d60e906402a0126091,31,0x544056006c018c02880528134029e04c805680e702a403dc06e00cf01560410082814201aa050c05700af028004f806a00870216050406b014b⟩, ⟨0x6f5f6a5b23d3703981c80ba05702b012607d03881a0092029,14,0xc00a7000200700be000c00ac043c02b807901b8033c0b2017d⟩, ⟨0x3300f90708280132093,6,0x6d80ce01e603dc06e00cf⟩, ⟨0x37af9a2133826012606802c012405200a,17,0x1002e002400e004402b403b803600f70218043c02b807901b8033c0b20033⟩, ⟨0x6f5c1f20eb07083201500a004982440d0058,52,0x2b8022401a8091014a03040c200bb007c02d00ad80330306046408e0122026c032c06300b9021804f0085017d018a02b00c100b202f405100a68087028604fc0a080d6020a041007a00ec01d602b8057814b01a803540a0013e021603dc06e00cf⟩, ⟨0x11883d81e80eb05c02dc150093,19,0x1f406c80d8016c0390093012a0172033006680d000f203dc06e00cf01d603b00820105⟩, ⟨0xd646a6c2900f1068824c12206802c0124014008,10,0x8019001a0238048801f003c03200650094⟩, ⟨0x1bd707c83ac1d20c8054024c0b0010,54,0xc3010102040338091013601da061c0c200ee020606140b1810c0224041c084016402fa03cc0628029027604f008500fa01580608059017a028805340438143027e050406b0105020803d007600eb015602b8057814b01a803540a0013e021603dc06e00cf⟩, ⟨0x6f5f5ec0eb07482a0126010,48,0x168060c0aa0119024404d806300c3014405800c400ac030402c80bd00f30302053405c80f701b8033c08b00ab01d603b007a0104020a03540a20143015c02bc0a0013e01a8021c0c00029027604f0085013f0216050406b014b⟩, ⟨0x35edac70498164092019,5,0x95006e00e006880d2⟩, ⟨0x37afb52d646a6f3a01e00e606702000ec07303901c20ca062024c12207d03881800b2055,39,0x380059803e00dc00f0022802201420090052008c018e00ec04700a702c2023c0540076012e0258016810d022e046006a8144028004f004e806c014a030c07b807700f801e406e00cf⟩, ⟨0x1babd646a6c29c0e106f827c12208f0388178092046,8,0x4e024804500b3012203800608028⟩, ⟨0x6f5f6a5ac8d4de7403c019c0c806382000e607203841b00d005802b812609104401f40e206002f012408c016,35,0x1e80b080a7007601b801e00b3004a03fc02000b5007c063001400a00176028c05200b9021c044c08b811801aa05100a0013c00d8029406180f700f801e406e00cf⟩, ⟨0xdebebd81d60e9054824c122059,81,0xf601e003c405980920126023c0470091018e032404a018d010c00c804d0095031601f0059014e01f804c408d8138025e04b0091813a0234047c090011e023a056405f0033031403e006180ee0158028805280ea02c0054804e80d101a401e408a80ab01d8041008281070210042407f00d50288050c05700af028004f806a013c021404fc04381800216050406b014b018803dc06e00cf⟩, ⟨0x1bd7da96b235360e607203841a209304881c40d005802b812406e00a,18,0xa3006f0028029c000801f01020520042007f011c024406380c90128044806a8140⟩, ⟨0xdeb83e41d60e105c02c014009304881c40d006002c015c09e049,53,0x18d014202c8052014e0262046c09c01230234036c08f8120023c0474019801602ac004c00080200292007c042008a0224051009e010a01f003dc0c7806c014a0370067817d027e050407a00ec01d6050c05700af0280035006b014b027c042c0828104⟩, ⟨0x1bd707c83ac1c20b8058028012609103881a00c005802b8140092046,51,0x63405080b201480538098811b0270048c08d00db023e048008f011d006600580ab0013000200800a4801f0224051009e010a01f003dc0c7806c014a0370067817d027e050407a00ec01d6050c05700af0280035006b014b027c042c0828104⟩, ⟨0xdeb83e41d60e106802a414009304881c40c00570248118012007,44,0x31a028405900a4029c04c408d81380246046808f8120023c047406d81590066005800980ec020804140a20143015c02bc0a0013e0216035009e010a027e050406b014b018801b005280f801ee03700678020⟩, ⟨0x1bd707c83ac1c20d006783341520a004982440e206002b812408c009,51,0x8801e003e007601dc05000c1018002c805180bb01740538098811b0270047c090011e01b605640198004000600140000192004000a805f8079021a05100a0013e021604f0085017d027e050406b014b01e803b007580c401f003dc06e00cf⟩, ⟨0x37af9d0070837c19e07602c015c08c037,5,0x30007c00bc06f80a1⟩, ⟨0x43a0ee07303781a00cf065032012604e,6,0x4800b8026004b405c80d2⟩, ⟨0xdebe6884380ec070834019a0ca06202a414009304881c40d0058026012407000a,12,0x7600d006e8165006602340ac812e023a01e406e00cf⟩, ⟨0x6f5c1f20eb07083201520a004982440e206803001600ae046,49,0x700166065007f8195032c020c00e8193011c02200c88112020e042007f0144027804280368079031e01b0052817d027e03d007600eb028602b8057814001a8041408200910320031007480f701b8033c043814101ac052c09f010b⟩, ⟨0x37afaf607583841900a9050024c12207103401800b0057,51,0x4e008f014e02b202c8019800f02ae029c0000031010a00680cb80f8015a0544036806c014a00a805f807901ee0370067810c022c04100828144028403540a180ae015e050009f00d4027804280be813f01e803b007580870216050406b014b⟩, ⟨0x37ae10007c83ac1520a004982440e205802b812408e038,40,0x27004780a70159016400cc0078157014e00000188085003400a805f80f701b8033c0860104020a03540a20143015c02bc0a0013e0216035009e010a02fa04fc0a080d6029603d007600eb⟩, ⟨0xdeb89981f20eb07082a414009304881c40d005802b8140092037,50,0x1700780162038407900e501cc02f405b812b026e049c09280db0242048008e8033002800580ab0013000200800a4801f033201c403680b900f204400890105027804280be813f028203580a580f401d803ac07480c401f003dc06e00cf⟩, ⟨0xce8067816e0a004981840be057,7,0xf402080a1019a03dc06e00cf⟩, ⟨0x6f5f3a00b805b828012606803081600ae050024811806c00a,27,0xfc01f002601bc01e003580b1005e066c0940124023a004800881560002052400f80cd01a001e407b80dc019e0438089013c⟩, ⟨0x1bd7d7b03ac1c20c8054828012609103881a00b0057,53,0x138023c05380ac80b20066003c01b00a700000664042801a033805cc0cd00f8015a053c053008b033000a805f8079022c04100828144028403540a180ae015e050009f00d4027804280be813f01e803b007580870216050406b014b01d203dc06e00cf⟩, ⟨0x1bd707c83ac1520a004982440e205802b812408e038,32,0x164003c07d80a700000664042801a005402fc07b80dc019e041008280d50288050c05700af028004f808580d402fa04fc0a080d6029603d007600eb⟩, ⟨0x37ae0e904981c40b4057,72,0x104029c030806f008800bc021819b0248047400b01560002052403f019e015a01b403d814f011603b8036009e0206067403c81120228045408b00ab0208041408000d201a2050806a8143015c02bc0a0013e01a803a407b80dc019e058c0c7018902fa03d007600eb010e0600014813b0278042809f809f01a6042c0a080d6029605980aa810c⟩, ⟨0x1bd7d926bdb58f9d007d03c41dc0ec07483981c80b0054824c0b0049,20,0x2a003b803600a2014a053c05680ea022c02ac0a100d5028602b805780d401d203dc06e00cf⟩, ⟨0xdebed4b591a9bce807803381900c704001cc0e407083601600ae050024c12208803e81c40c0051024811806e007,10,0xa818d007c02840608091014802ec0450094⟩, ⟨0x1bd707c83ac1c20a9050024c12207103401800b0055024811806e007,52,0x142063405200c7011c0200009007e003e0684059014e0262046c09c01230234047c090011e023a036c0ac80be00660560086011201d804100828144028602b80578140027c042c06a013c021404fc0a080d602960310036807901f003dc06e00cf⟩, ⟨0xdeb83e41d60e1054828012609103881a00c005802a812408c037,41,0x2c0132028005900a3029c04c409c011f023c036c0ac8094006600200a4800a001c00000d1002a017e04480a20140027c042c09e010a02fa04fc0a080d6029603d007600eb01f003dc06e00cf⟩]
def os : List (Nat × Nat) := [(366,0xdebeeaf647a6ece803e81dc0e907303901920ba05702b015009304881c80b0025), (367,0x37af9fd07582dc1500a6050024c06c0320170090012006), (368,0x1bd707582dc1500a6050024c06c0320170090012006), (369,0x37ae0eb07483841920b705402801260670308160060024), (370,0x1bd707583a41c20c905402801260670308160060024), (371,0x34dc0ba05b02b8158036), (372,0x6f5c1d60a8050024c0cc036016809c048009), (373,0xdeb83ac1d20e1054024c12206601b009c048009), (374,0x6f5f3fa0eb07082d8140093032818406e030014809c048009), (375,0x37ae26607583a41920a804982440b0030), (376,0xd7b6b1c2f00e907303901920930390160062029), (377,0x5e00f207603401940b0038), (378,0xfd07c83ac150093), (379,0xdebebd81d60e9064824c122058), (380,0x6f5f4dc0ba05702b012607d03881a00ca029), (381,0x1a6e05d02b815800b), (382,0x1bd707c83ac1d20c9054024c122059), (383,0x11483e01d60e90708304150091), (384,0x6f5f5ec0eb0748324126091), (385,0x1af60bc03e01d60e906402a0126091), (386,0x6f5f6a5b23d3703981c80ba05702b012607d03881a0092029), (387,0x3300f90708280132093), (388,0x37af9a2133826012606802c012405200a), (389,0x6f5c1f20eb07083201500a004982440d0058), (390,0x11883d81e80eb05c02dc150093), (391,0xd646a6c2900f1068824c12206802c0124014008), (392,0x1bd707c83ac1d20c8054024c0b0010), (393,0x6f5f5ec0eb07482a0126010), (394,0x35edac70498164092019), (395,0x37afb52d646a6f3a01e00e606702000ec07303901c20ca062024c12207d03881800b2055), (396,0x1babd646a6c29c0e106f827c12208f0388178092046), (397,0x6f5f6a5ac8d4de7403c019c0c806382000e607203841b00d005802b812609104401f40e206002f012408c016), (398,0xdebebd81d60e9054824c122059), (399,0x1bd7da96b235360e607203841a209304881c40d005802b812406e00a), (400,0xdeb83e41d60e105c02c014009304881c40d006002c015c09e049), (401,0x1bd707c83ac1c20b8058028012609103881a00c005802b8140092046), (402,0xdeb83e41d60e106802a414009304881c40c00570248118012007), (403,0x1bd707c83ac1c20d006783341520a004982440e206002b812408c009), (404,0x37af9d0070837c19e07602c015c08c037), (405,0x43a0ee07303781a00cf065032012604e), (406,0xdebe6884380ec070834019a0ca06202a414009304881c40d0058026012407000a), (407,0x6f5c1f20eb07083201520a004982440e206803001600ae046), (408,0x37afaf607583841900a9050024c12207103401800b0057), (409,0x37ae10007c83ac1520a004982440e205802b812408e038), (410,0xdeb89981f20eb07082a414009304881c40d005802b8140092037), (411,0xce8067816e0a004981840be057), (412,0x6f5f3a00b805b828012606803081600ae050024811806c00a), (413,0x1bd7d7b03ac1c20c8054828012609103881a00b0057), (414,0x1bd707c83ac1520a004982440e205802b812408e038), (415,0x37ae0e904981c40b4057), (416,0x1bd7d926bdb58f9d007d03c41dc0ec07483981c80b0054824c0b0049), (417,0xdebed4b591a9bce807803381900c704001cc0e407083601600ae050024c12208803e81c40c0051024811806e007), (418,0x1bd707c83ac1c20a9050024c12207103401800b0055024811806e007), (419,0xdeb83e41d60e1054828012609103881a00c005802a812408c037)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 366 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1e58f147843991cc0cb46543211900c706263081828b985ca2d71658b0055e29e14a09f84682140f587743b81d70d4867831817d0a8854029c1480a1043021610608284001fa0e807383941c20c605b82c41600ac051826c12a08203f012008804201f002400a003 else (if page<2 then 0x3259928c8c63531698a8c486052f49790b985ca2d716b4b4458e2c61608afe57d2bb95d4ae85682b3158cabc54429b14d0a6452f28b942ca084ff27a93d09d24e525d92d88dc46d234918c8b2453222911087a43921b90c884e42620e906482240a2010fb87b63cf else 0x4dea6312e696b4b3a58d25c8e3470a37d1a48c746022f112889143f21d90e086541ea0550288103fe9fccfba7cf3e71f20f747b03c99e30f1277a3b99da8eb875b3a99d44e7673338f1c40dfa6fc3711b34d986c734b9a50d2669234699f0ce266d334999ccac655)) else (if page<4 then 0x670b30996cc74635b1a18ccc65631b14988ac3f618b0b984ec1f60db0617f2bee5ea2ed974ab935c82dc56dab625b02d7967cb39599acad62aaec56eab4d544a7b53ba9c54e0a6f53729b54d8a6b534a99d4cca6452ca9614aea5652aa93d49aa46520a8e941a9e2 else (if page<5 then 0x7b4bd9deccf5a7ac3d25e8cf4479dbcc1e5cf2d78e3c6de2aef57783bbddbaed876abb29d8cec575e3ae1d66ea77513a69d32e9874bba59d2ae8f746ba11cfae717353975ca0e3770d3819be6de66ecb719b7edb26b835b5ad8d6a6b4b58dab2d4f69db469a32cf5 else 0x24b925b92d49664b125792b495643120590148023c11c68e246262f91588abc50a267132896c4ae2490f6879c3ae14d0a184fc25211706782c40ba04d024808403e004ff07c03deded8f6b))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3973) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.u25Bank6534) (i-0) := by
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
theorem origin1Pg324 : ∀ k : Fin 2, 3973 ≤ seedRef (324+k.val) ∧ seedRef (324+k.val) < 4104 ∧ seedMask (324+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (324+k.val)-3973) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 324 ≤ i) (hi : i < 326) : 3973 ≤ seedRef (i) ∧ seedRef (i) < 4104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-3973) := by
  have h := origin1Pg324 ⟨i-324,by omega⟩
  rw [show 324+(i-324)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 3973 ≤ i) (hi : i < 4104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh1) (i-3973) := by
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
theorem origin2Pg326 : ∀ k : Fin 10, 4104 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 4257 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (326+k.val)-4104) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 336) : 4104 ≤ seedRef (i) ∧ seedRef (i) < 4257 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-4104) := by
  have h := origin2Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4104 ≤ i) (hi : i < 4257) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh2) (i-4104) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4104+(i-4104)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt2 (i-4104) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg336 : ∀ k : Fin 4, 4257 ≤ seedRef (336+k.val) ∧ seedRef (336+k.val) < 4340 ∧ seedMask (336+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (336+k.val)-4257) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 336 ≤ i) (hi : i < 340) : 4257 ≤ seedRef (i) ∧ seedRef (i) < 4340 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4257) := by
  have h := origin3Pg336 ⟨i-336,by omega⟩
  rw [show 336+(i-336)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4257 ≤ i) (hi : i < 4340) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4257) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4257+(i-4257)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4257) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg340 : ∀ k : Fin 6, 4340 ≤ seedRef (340+k.val) ∧ seedRef (340+k.val) < 4414 ∧ seedMask (340+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (340+k.val)-4340) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 340 ≤ i) (hi : i < 346) : 4340 ≤ seedRef (i) ∧ seedRef (i) < 4414 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-4340) := by
  have h := origin4Pg340 ⟨i-340,by omega⟩
  rw [show 340+(i-340)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4340 ≤ i) (hi : i < 4414) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-4340) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4340+(i-4340)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-4340) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg346 : ∀ k : Fin 5, 4414 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 4499 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (346+k.val)-4414) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 351) : 4414 ≤ seedRef (i) ∧ seedRef (i) < 4499 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-4414) := by
  have h := origin5Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4414 ≤ i) (hi : i < 4499) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-4414) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 4414+(i-4414)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-4414) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg351 : ∀ k : Fin 2, 4499 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 4570 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (351+k.val)-4499) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 353) : 4499 ≤ seedRef (i) ∧ seedRef (i) < 4570 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-4499) := by
  have h := origin6Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4499 ≤ i) (hi : i < 4570) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh6) (i-4499) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 4499+(i-4499)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt6 (i-4499) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg353 : ∀ k : Fin 5, 4570 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 4639 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (353+k.val)-4570) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 358) : 4570 ≤ seedRef (i) ∧ seedRef (i) < 4639 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-4570) := by
  have h := origin7Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4570 ≤ i) (hi : i < 4639) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh7) (i-4570) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 4570+(i-4570)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt7 (i-4570) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg358 : ∀ k : Fin 8, 4639 ≤ seedRef (358+k.val) ∧ seedRef (358+k.val) < 4701 ∧ seedMask (358+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (358+k.val)-4639) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 358 ≤ i) (hi : i < 366) : 4639 ≤ seedRef (i) ∧ seedRef (i) < 4701 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-4639) := by
  have h := origin8Pg358 ⟨i-358,by omega⟩
  rw [show 358+(i-358)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 4639 ≤ i) (hi : i < 4701) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-4639) := by
  simpa only [show 4639+(i-4639)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25FreshAt8 (i-4639) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4701, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State8) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs340 : i < 340
  · by_cases hs326 : i < 326
    · by_cases hs324 : i < 324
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
    · by_cases hs336 : i < 336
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
  · by_cases hs351 : i < 351
    · by_cases hs346 : i < 346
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
    · by_cases hs353 : i < 353
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs358 : i < 358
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
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.u25State9]
  by_cases h : i<4701
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4701 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4701) hj
    change Sat f (wantedMask (i-4701))
    rw [q]
    exact outGood f good _ hj
