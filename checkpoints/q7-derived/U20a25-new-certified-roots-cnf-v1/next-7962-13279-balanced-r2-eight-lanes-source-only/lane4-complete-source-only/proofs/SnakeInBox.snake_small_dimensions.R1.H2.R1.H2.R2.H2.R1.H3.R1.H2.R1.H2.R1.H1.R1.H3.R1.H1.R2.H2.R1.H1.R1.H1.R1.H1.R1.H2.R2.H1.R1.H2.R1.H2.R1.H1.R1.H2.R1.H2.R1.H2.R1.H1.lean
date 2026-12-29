import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8c010407001d00c8058028008, 0x46007002000c8058028008, 0x6f5f4d80b7040010406e0300148090040008, 0x4a00700300148098048008, 0x9403a812606801b80c0052008, 0x5200d00580280124088008, 0x9302480a4014009, 0xcd106601700a004980a4014009, 0x112009, 0xcd1046013009302c012403e00a, 0x334411804c024c0b004901c00dc04000a, 0x2500ea04981c40d004901b80c005200a, 0x41806a01d00b805800a, 0x1e00b, 0xd3702a005000b, 0x9600b, 0xd600b, 0x34d800b, 0x8800c005202000c804401c00c, 0x4700b803c010007402800c, 0xa603300d805c028013409400c, 0x1b405a00d, 0x11a00d, 0x65d8120010, 0x208084032011, 0x37afa6c13381d00d004101800a4048014, 0x8240e803c01c00c8048014, 0x8500e803c01c00c8048014, 0x74032015, 0x4a015, 0x7a015, 0x5b80dc04e017, 0x5b80dc066017, 0x6688130018, 0x20808403e019, 0x308104042019, 0xce806d81ec0b8053024c042019, 0x334410005f02e01600a004d025011801c, 0x668813801c, 0x20808403e01d, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81840ba01d, 0x13a01d, 0x19d010e83f81c00be05b828012601e, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x30810404201f, 0x2080fc06e01f, 0x3f81840be01f, 0x375610107c830408203c01c00dc060020, 0xf0075032015009304001c80d003e01e00dc060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x6f5b75214008083e418204101f00e0060020, 0xb0038010006102f01700b0020, 0x60810407a021, 0x60810407e021, 0x608204082021, 0xb4052025, 0x194052025, 0x1a40ca025, 0xea025, 0x4a00d006501c00c0052026, 0x1b80bc052027, 0x5b80dc066027, 0x5b80fc06e027, 0x5b81dc06e027, 0x14e027, 0x34dc0a801d00b8058028, 0x19fe05602a0058028, 0x6c901c00a80430180074028, 0xd3702a00d6028, 0x69b0150028, 0x348194092029, 0x3881a40ca029, 0x1a6c02080fc06e02c, 0x3e81b40ca02d, 0x15a02d, 0xd36010407a02e, 0xd2167fc15c02e, 0x68f815c02e, 0x2080fc06e02f, 0x3f81c40de02f, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5b80fc06e033, 0x104072037, 0xfc076037, 0x3f810407e037, 0x674033c0e105b824c07e037, 0x5f82dc14e037, 0x99816e037, 0xd3668fc17403a, 0xbf02000fe07d03b017807c03b, 0x1a4006082c412203b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0x5f010007d03d01d00d803c, 0x60810407e03d, 0x1f408203d, 0xea03d, 0x60820408203f, 0xd91024c0c003f, 0x67403300d805c026412603f, 0x17e03f, 0x494040, 0x5f010007d03601940b8041, 0x20904001f40e406c03501980b8041, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37520fe07e02040c2041, 0x37560fc04001d00d6041, 0x4081f40e2041, 0x4081fc0fa041, 0x80830417e041, 0x1b40ca045, 0x6a68190048, 0x38814409a049, 0x30814409e049, 0x3881840a2049, 0x1ca06d033819604a, 0x19604b, 0xe603b01b80d0066832811804c, 0xd646a6c19804c, 0x6b1819804c, 0x3e81b40ba04d, 0x3e81b40ca04d, 0x6b1819c04e, 0x1a2051, 0x1b2059, 0x1bab07e02000d605c, 0x37560fc04001e80d805c, 0x1ba05d, 0x1be05f, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0x6d4b6460ea03901a80cc064, 0x20d03901a80cc064, 0xda76c841c8064, 0xd9e6c941c8064, 0xce065, 0x1b40d2065, 0x3e81c40da065, 0x1f40ea065, 0x1ce067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0x36460f007501c80e006a, 0xdbe6d3c1d406a, 0x1baacbb02180e406b, 0x1da06d, 0xdbe6c841e0070, 0xdd56df41e4072, 0xd926b1c126073, 0x6c88126073, 0x1ea075, 0x1f2079, 0x9281f607b, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x3100c80540240112086, 0x31c0ce057024011e086, 0x43a0ff05f02b814009f04d0258120086, 0x126087, 0x3300b80500264126088, 0x7201d00d00648318188088, 0x58824411e089, 0x43a0ea05d02b815808a, 0x12608b, 0x6701780a004e826812808c, 0x58824411e08d, 0x18c06602b012008d, 0x56827412208d, 0x2b414a08d, 0x2c415a08d, 0x67817c0a004f826812c08e, 0x6882c412208f, 0x788304162091, 0xd1f0304162091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x3300f90708280132093, 0x136093, 0x21d075030417c0ba058828013e093, 0xef06781fc0e005f028013e093, 0x8741f80fb07082f813e093, 0x33c0ff07082f813e093, 0x6d81fe0f905c02dc14c093, 0x166093, 0x1fa07e03ec174093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x3640093, 0x6eab750093, 0x67019a0bc0500274134094, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x7601c00d906b0350190098, 0x7c8364192099, 0x7c83841b2099, 0x8741f40be05e02ec16409a, 0x8841f40be05e02ec16409a, 0x7f83f41ec0ee05f02ec16409a, 0x49609a, 0x6082fc16e09f, 0x7f837c19e09f, 0xe004001820be05e02e01600a0, 0x1c008003fc1c00c105e02e01600a0, 0x21c07202b01500a5, 0x23107202b01500a5, 0x2c415a0a5, 0x7382dc15e0a7, 0x39c18e0a7, 0x3a41ce0a7, 0x3bc1ce0a7, 0x1760ad, 0x6082fc16e0af, 0x7c02000f107703a01a00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7c83dc1ce0b7, 0x7e02000fd07c83d81d00b7, 0x7f83e41ee0b7, 0x7e01fa0f907b03601820b8, 0x7e02000f907b03d01920b8, 0x7e02000f907b03d01d00b8, 0x7f82000ff07d03d81dc0be, 0x4940c0, 0x8083e41c20c1, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x1c407203501980c5, 0x7c83841b20c9, 0x7c83a41ce0c9, 0x7701f80e006e83681a80cc, 0x3f010007c83d81d00d8, 0x21d07903a81cc0e4, 0x22107903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda76c841cc0e4, 0x7c83c41d20e7, 0x7f83c41de0e7, 0x43a0f907903c41d40e9, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x3f41f20f5, 0x37ae111, 0x41a119, 0x42a119, 0x37ae119, 0x37ae11d, 0x410129, 0x41a129, 0x428129, 0x37ae129, 0x408141, 0x410141, 0x418141, 0x37ae141, 0x42a149, 0x37ae14d, 0x37ae161, 0x418171, 0x41217d, 0x37ae17d, 0x40a17f, 0x438189, 0x46218d, 0x43a18f, 0x438199, 0x440199, 0x44a199, 0x462199, 0x43819d, 0x44219d, 0x44819d, 0x45019d, 0x45a19d, 0x46219d, 0x43a19f, 0x44019f, 0x43a1b7, 0x4381c1, 0x4581c1, 0x4621c1, 0x44a1c5, 0x44a1c9, 0x43a1cb, 0x4521cd, 0x44a1d9, 0x4381dd, 0x43a1df, 0x4381f1, 0x4381f9, 0x4401f9, 0x4601f9, 0x43a1fb, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d9a41, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x36a5b3d, 0x37adbab, 0xdeb899c126030014808003200a, 0x19a204e0260082021, 0x39416e093, 0x6701fa0e105e028013a093, 0x11c010007402800b, 0x6f5b753b7c0fc04001f20e705b824c102061, 0x674016e0a8050024c06c030, 0x1babce808741f20ea05e02dc1500a0049818407c030, 0x1f907c83801780b7054028013a093, 0xd4d66882500f906c824c0ca03801800a404c00a, 0x3647a9a09403e41d40e9073824c0e406a01b80c005200a, 0x19a20fc04a01fa0f907b03a81c20bc05b828013a09301b80c005200a, 0x37af9d00db03e41ec0e106c82dc12603701800a404200a, 0x6eaf4db9a20fc03e41ec0ea07082dc12608103500dc06000a, 0x1babce808741f20ea05e02dc1500a004e824c07c030, 0x1bd7075038016e093032818006e0300148074014008, 0x1babd36674043a0f907502dc1500a004e024c0c0030, 0xdebe6884ce09c04c024c060029, 0x6eaf4db9d010e83e41d40b7050027012606001f00dc060029, 0x3f210007e83e41d40bc05b82a0140093, 0x1babce808743f20f907502f016e0a8050024c07c030]
def ts : List Step := [⟨0xdd5e74043a0f907502f016e0a8050024c07c030,45,0xd301c8036c07e002f01ac009c0a3803502a60568007004902b003d004601430196050409f8156005400980aa014d01d803f409500bb0188032807480f3029004f002c014c00d6036805f0113028a05000a100c9⟩, ⟨0x21c07c83801780b7054028013a093,19,0x2d006f80d1020c03ec05800d0019e031806400ba018803a407980da017c05200910133⟩, ⟨0x375621c07c83801780b7054028012606101f00dc06001d,25,0xe101be034406f0106014c02900380036006600a401400ba018803a4079814800b0044c0a2812b005401ac06d00be⟩, ⟨0x37579a210e03e41d40e005e02dc1500a004980f806e030,27,0x554003804a002204fc0468141012a0224045008c01fe050c045815d004c057005500ca01d203cc06d00be029004140a2811e⟩, ⟨0x37afa6cce808702000bc05b82a014009d04981f4060019,44,0x1440360094806200bc02d80500060017202c406880dd01be036c059802f002e008800c003b028c0128008813d0176031007480f3029004ec09e005d0298046409580b0010e034009100ba00ca01ac06d00be⟩, ⟨0x3757b23cd1099c3300fc07502e014009303901980b803701800a403200a,17,0x6c01240234042803b00080518003806b01e6036805f010f023204140a280a4⟩, ⟨0x6eaf6479a213387c033010007e03a81ce0cc05c0280126078039017009a03701800a403200c,35,0x2e00740102002e025c04c00a60024020c039807400760050030808101280234007800d0020058006500f30276041c08a8119020a051403280a400d6036805f0095⟩, ⟨0x1babce808701f20ea07082f016e0a80500274126030,49,0x8100d802340a9800e009205840760095013c03fc0a180cb00fc050409f815f002c021c05200b001a0033c0a480ba019401ac074814800ba053008c80a1020a05140a001420192048809a813601e803cc06d00be004202f408f013c⟩, ⟨0x6eaf3a00f907502f016e0a8050024c07c030,35,0x32c07f814101d804fc0a9800e0094012401a802a02ae051c0130162017a057809b011e02b603280a4013c00b001ac06d00be00ba05300898105028a05000a100c9⟩, ⟨0x37579d008003e41e80ea07002dc1500a004e024c0c0030,26,0x78813602a005580250011027e050407600890114023007f8143011602a806500e901e6036805f01480298043c0828145⟩, ⟨0xdd5e7401f20ea07002f016e0a80500274126030,78,0x3d807c00fa03e005600d4015602b405b80b101ba04b00988132025e04b80900126024a049006800800136021c03180620144028005200f201e203f007680dc016c02a407280e301c80388017002f014c00cc069803100b40190033803a00d404640b18145018c02a806400c7017402ec06200e901e601600a6006b01b402f80a70128025404c009d00ec01fa05700a400ca⟩, ⟨0x3753b7cd4d668843a1f809404001f20ea05b824c10206503080e0060029,22,0x2280c3029e01c407e00ed0206027003700cd00d603a407980da017c04a807600fd02900328008813f⟩, ⟨0x1a9a0fc04a02000fd07c83d81d40b704980dc060029,13,0x6000801dc04b00f001da041807480f301b402f8008813f⟩, ⟨0x37afa9acd1099c3f010007c83d812606501e80dc060029,16,0x1f8053c04b004100320140033001e00b001ac06d00be002204fc01e810f⟩, ⟨0x37afba9dbe6a6b3a021d0fc04001f20ea05b824c0ca06101f00dc060029,30,0x7e014f01c8011406980db005e00c001a816802cc044c08780bb018803a4079813c00b001ac06d00be00ba04a807600fd02900328008813f⟩, ⟨0xdeb6ea75359d00fc06d82000f907b03a016e09304001940c203e01b80c0052020,34,0x2f805e0064014801780a501d4039c06d80c301a601100208045029e043408d0112022000d805180fc01da02ec06200e901e604f002c006b01b402f8008813f⟩, ⟨0x1bd6dd4edf35359d00fc06d82000f9075039c16e0a804981c80ca06101f00dc060020,28,0xac045c02a010d014a0140005807a018600d003b809c01c803e8080809602d4033403580e901e6036805f00ec0022012809f814b⟩, ⟨0x6ea76f9ac6ce808743f010007c83a81c00b70540280126072032818407c030,60,0xec018c0028114023001e40258006021c043003b80a20140053c06a8084014603c807880fc01da039407200450104034c06e00c001b60084017002f0072008c018016b029605a405d80c401d203cc09e0058029801ac06d00be025004a809a013a01d803f40a400ca0022012809f8141⟩, ⟨0x3753b7cd63674043a1f807c83a81c00b70540280126072032818407c030,33,0x112006e04340878040009800c0022809c005a034c07a80f700ea05b005d80c4019a03a40798058029801ac06d00be025403b007e81480194012809f8141⟩, ⟨0x67401f20ea07002f016e0a80500274126030,60,0xc6013808c00a30218043c05100a0029e03c807880fc01da03dc07280e4005a034c026804300620190033806a02da023c04c804a0022027404d013f0116027c0a08104019c03300b280ec01fa04e8095014e02b802a805d80c40194033407480f3029004ec09e0058029801ac06d00be⟩, ⟨0x46210005f02f01700a004c824c12208f,8,0x15a0374055812d024203cc06d00be⟩, ⟨0x37579d010e83e41d40e005b82a014009c049818007e030,6,0xa0808c027e050c0ab0068⟩, ⟨0x1bab0fc04001f20f6074038016e080030817804001d,8,0x7000ac04200a401f803b408b0145⟩, ⟨0xdd5e74043a0f907503801780b70540280126030,68,0x2a0218009804700380398015815700420314052016f02b204e00b88170014403c802880a801ca039007100dc0110034c05b002e01fa04e809c811d025404a005500bb01880328074814800ba04f80a001420192042c0a2806a00ce014c019803a005400980b7013c00b003cc017803101dc029802d0163029801ac06d00be⟩, ⟨0xdd5e7403f01980c403e41d40b705882a014009c04980fc060029,60,0x13c02380a08095027e03f8006004d012001c80a500ed025200f001f003f003a025805b0003000802b4053800801aa02ac0348157015402ec06500e902900174085810f00d4019c02c8053008605100828145006600e8015002602780160079802f006203b8053005a029801ac06d00be⟩, ⟨0x6eaf3a00f907503801780b70540280126030,57,0x4e00c2023401580a4012a02780240106014003fc0a180d10196037c0a0804f027e0118025004902e6037409b012b023c046c0b9003300a60164033803a00d404640828163028a02a805d00c4019403a4079814800b005300a00142019200a8013016e027801ac06d00be⟩, ⟨0x6f5f753a6c0db03f01f20b7049818406e0300148090040008,12,0x186011403880030004043c07480f300b001ac06d00be⟩, ⟨0xea04981f40e406a032818407c03701800a403a008,15,0x10049010d00da0448088802b006c01bc02c002800d6036805f0091⟩, ⟨0x6ea74d81b607e03e416e09303e018406e0300148090040008,2,0x518175⟩, ⟨0xce808741f20ea07002f016e0a8050024c07c030,39,0x56407b017702ec001c090813802da03a4079814c019c00a0045802602dc01ac06d00be002200f40478099013a032804d009f020802a809d813c019a0520025013f028203300ba012a⟩, ⟨0xcd107e42000be05e02dc1580a8050024c12208f01c00c8060029013009003a00a,22,0xd010c00380280001802101a4001c0b780e0024204dc09c00ba018803a40798148005401ac06d00be⟩, ⟨0x674043a0f907503801780b70540280126030,71,0x18801581180146043008780a0029e03c407e01790144036407900a9015c03dc05b00e501c80388027802d005e034c0268057008600c4033806a02f004e80950128015e02ec06200e901e601600a6002a004c05b803580da017c03380458011007a023c025013f02820330076010001320274065009a013e04100550174027604f00668148⟩, ⟨0x6f5f5359a213386601f20ea05c028013809303280dc060029,10,0x3b804b01aa02f00020157021e001c008813f⟩, ⟨0x37adba9dbe07e01f20ea05b82a0126072035018407c03701800a403a008,23,0xd00808096029603c007680f6020c028c0bb00e901e600a8014006b01b402f804780ec020002640668148⟩, ⟨0x33a00f907503801780b70540280126030,53,0x6d009c00ac051810601a2037c086004f00060134021806702f805ec0038136023c05e801e8091011e02640250011013a026809f808b013e050408200ce019805d0013016e015402e806200ca019a03a40798148027604f002c006b01b402f802e814c⟩, ⟨0x37af9d013386d81ec0b804980e00600290120064014008,5,0x450048000c0a3010f⟩, ⟨0x37adba9dbe070031810006602f016e0a0049823410207d,15,0x2c805c00b501ba03ac04e00a500e601d0066806b01d203cc06d00be⟩, ⟨0xce808743f20f907502f016e0a80500274126030,63,0x1140120003006a0430088806d02fe020403280a302fc021c03f8021016003400678007017a04b408e01270242056409c00ba01d20160035805d01e803cc06d00be0254025407600fd019c004401e808f01320274065009a013e0410055013b027803340a4004a027e0504066016300b604a00a6017d⟩, ⟨0x353412807c83a81d20e704980dc060029,7,0x1803b800401f40258008813f⟩, ⟨0x37afa9ace807e036c0f9075039c1c20b704980dc060029,20,0xee00280a900f901ac021007e0181021e042809e005800d603d007980da017c03b0008813f⟩, ⟨0x1a9acd107e01fa0f907b03a81c20bc05b828013a09301b80c0052020,19,0x28084807701ac021008700f001de054408300e900b001ac07a00f301b402f8008813f⟩, ⟨0x37adba9dbe6a6b3a021d0fc03e41d40e105b824c10207d03280e0060029,35,0x424004810e00ee053c07c80d6010803f0022802f0206030c06100eb013802940398074019a01ac074813c01e803cc06d00be025004a807600fd02900328008813f⟩, ⟨0x6ea76f9a9ace808743f00f907503841780b7050027412606501b80c0052020,32,0xee002807c80d6010803f00c08108021a044801a80650308028c0c1813c00b001ac07a00f301b402f802d812801d8004409f818201fa0520065012a⟩, ⟨0x33a01f80db03f41f20e707082dc126021,13,0x210048035807200ef01da03a409e00f401e6036805f00ec⟩, ⟨0x1a9ace807e036c12807c83d81d40e707082e012606501b80c0052021,16,0x480114010814f01ac03f00c0813c00b001ac07a00f301b402f8008813f⟩, ⟨0x1b7cd6307e02e00f907b039c1c20bc050027413209304001f40ca030,22,0x2a8078012601fc03b809c019e03e80808096024603f008f80d6017a02e806680f401e6036805f0141⟩, ⟨0x674043a0f907502f016e0a80500274126030,59,0x2cc01280ae017e035c06080e200b800bc00b8024004400600108188022e04340c380a3030c00ec0c28182030000b005780ba018801ac07480f401e6036805f012a01d803f4067004a027e0504066008f01320274065009a013e0410055016300b604a00a6017d027604f00668148⟩, ⟨0x2dc0e803c01c00dc04e0240100064028008,5,0x10900360004021001f⟩, ⟨0xdd4ea6b3441f907c83a81c20bc05b82a014009c049819406e030,33,0x40042400d010e0218000c0c500940038028c0a3802102f6001c05e812102b204e0074805800ba03d00798011007a012809f802a004c01ac06d00be⟩, ⟨0x3753b7cd4d674043a1f809403e41d40e105b824c0ca03701800a404001d,33,0x1a003804440210021006a053c06b0184012803f0051818102ce04f002c00f401e6016c09400ec002204fc01e802a00d6036805f018201fa0520065012a⟩, ⟨0x1ba9dbe6a6b3a021d0fc03e41d40e105b824c0ca03701800a404001d,34,0x5007701ac021007800ef020c028c0c2003502240424086810e031803a409e005801e803cc02d812801d8004409f802a00d6036805f018201fa0520065012a⟩]
def os : List (Nat × Nat) := [(347,0xdd5e74043a0f907502f016e0a8050024c07c030), (348,0x21c07c83801780b7054028013a093), (349,0x375621c07c83801780b7054028012606101f00dc06001d), (350,0x37579a210e03e41d40e005e02dc1500a004980f806e030), (351,0x37afa6cce808702000bc05b82a014009d04981f4060019), (352,0x3757b23cd1099c3300fc07502e014009303901980b803701800a403200a), (353,0x6eaf6479a213387c033010007e03a81ce0cc05c0280126078039017009a03701800a403200c), (354,0x1babce808701f20ea07082f016e0a80500274126030), (355,0x6eaf3a00f907502f016e0a8050024c07c030), (356,0x37579d008003e41e80ea07002dc1500a004e024c0c0030), (357,0xdd5e7401f20ea07002f016e0a80500274126030), (358,0x3753b7cd4d668843a1f809404001f20ea05b824c10206503080e0060029), (359,0x1a9a0fc04a02000fd07c83d81d40b704980dc060029), (360,0x37afa9acd1099c3f010007c83d812606501e80dc060029), (361,0x37afba9dbe6a6b3a021d0fc04001f20ea05b824c0ca06101f00dc060029), (362,0xdeb6ea75359d00fc06d82000f907b03a016e09304001940c203e01b80c0052020), (363,0x1bd6dd4edf35359d00fc06d82000f9075039c16e0a804981c80ca06101f00dc060020), (364,0x6ea76f9ac6ce808743f010007c83a81c00b70540280126072032818407c030), (365,0x3753b7cd63674043a1f807c83a81c00b70540280126072032818407c030), (366,0x67401f20ea07002f016e0a80500274126030), (367,0x46210005f02f01700a004c824c12208f), (368,0x37579d010e83e41d40e005b82a014009c049818007e030), (369,0x1bab0fc04001f20f6074038016e080030817804001d), (370,0xdd5e74043a0f907503801780b70540280126030), (371,0xdd5e7403f01980c403e41d40b705882a014009c04980fc060029), (372,0x6eaf3a00f907503801780b70540280126030), (373,0x6f5f753a6c0db03f01f20b7049818406e0300148090040008), (374,0xea04981f40e406a032818407c03701800a403a008), (375,0x6ea74d81b607e03e416e09303e018406e0300148090040008), (376,0xce808741f20ea07002f016e0a8050024c07c030), (377,0xcd107e42000be05e02dc1580a8050024c12208f01c00c8060029013009003a00a), (378,0x674043a0f907503801780b70540280126030), (379,0x6f5f5359a213386601f20ea05c028013809303280dc060029), (380,0x37adba9dbe07e01f20ea05b82a0126072035018407c03701800a403a008), (381,0x33a00f907503801780b70540280126030), (382,0x37af9d013386d81ec0b804980e00600290120064014008), (383,0x37adba9dbe070031810006602f016e0a0049823410207d), (384,0xce808743f20f907502f016e0a80500274126030), (385,0x353412807c83a81d20e704980dc060029), (386,0x37afa9ace807e036c0f9075039c1c20b704980dc060029), (387,0x1a9acd107e01fa0f907b03a81c20bc05b828013a09301b80c0052020), (388,0x37adba9dbe6a6b3a021d0fc03e41d40e105b824c10207d03280e0060029), (389,0x6ea76f9a9ace808743f00f907503841780b7050027412606501b80c0052020), (390,0x33a01f80db03f41f20e707082dc126021), (391,0x1a9ace807e036c12807c83d81d40e707082e012606501b80c0052021), (392,0x1b7cd6307e02e00f907b039c1c20bc050027413209304001f40ca030), (393,0x674043a0f907502f016e0a80500274126030), (394,0x2dc0e803c01c00dc04e0240100064028008), (395,0xdd4ea6b3441f907c83a81c20bc05b82a014009c049819406e030), (396,0x3753b7cd4d674043a1f809403e41d40e105b824c0ca03701800a404001d), (397,0x1ba9dbe6a6b3a021d0fc03e41d40e105b824c0ca03701800a404001d)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 347 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2ba15c4ad25672a094f0a7452a2861420a084ff27e13a09aa4cb262130097e4a8252926892a49224412189003f01f68f947b43b21d70dd86e636b1ab8d506a22e616f89e04de25611c08ac454223111087843421210688244102020eb875439c1c20d906b831e18e else (if page<2 then 0x44ca25d12087e438214909c84d424a070ff87eb3f39f8cfc27e03ef9f74fb47d93e79ea0f407953c71df4ef27783bb1dd0ee67673ac9d54e3871537b9bc4dda6eb35999f8cf866c32f996ccb26513241908c3c6012fe1780b945b82d7968cb405982cb9650b08576 else 0x67e33d99e6cf067633a999accc64031a98bac5b625b121886c31610b0517c6bd55da2d955e4aef5722b795baada56cab25578aac54a2a4d514a78537a9694a8a475222909464a12506281940aa0250027b13d29b04d4a68d34099e4ca2619308966482233515a8aa)) else (if page<4 then 0x827c12a09301b7e23ecdf5af777b23d8dec0f5c7ac3d1de38f147893c45e20f0e784bc11e04edd7623a9dcb6e5a72cb94dc64e2c713b809c02df76f6b6a5b44d9d6ce3665b26d7e6ad34b5a58d2b69534a1a4ed256923489a42d2068fb479a36d1868734019fecfd else (if page<5 then 0x93a49ce4e5267932c95a495249922c91247121a90a48423ff1f68f9479a3c71e28ef474a36b1b48d9c6ca3631b08d7c6ba34f1a48d1c68a3231908c2c5e22ef1728acc512241111880c3f61f90fb873c3961c70e2866c30217d0bc859c25e0e9073834c1960c5052 else 0x5266931497a4b5256925491a47d21e90d483a40d1f28f746fa32d17a8b143ca05cc46521289942c9e64f1276))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 6, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4753 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 326) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4753 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4753) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u25Bank9877) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg326 : ∀ k : Fin 1, 4855 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 4908 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (326+k.val)-4855) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 327) : 4855 ≤ seedRef (i) ∧ seedRef (i) < 4908 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (seedRef (i)-4855) := by
  have h := origin3Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4855 ≤ i) (hi : i < 4908) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh3) (i-4855) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4855+(i-4855)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt3 (i-4855) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg327 : ∀ k : Fin 1, 5112 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 5163 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (327+k.val)-5112) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 328) : 5112 ≤ seedRef (i) ∧ seedRef (i) < 5163 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5112) := by
  have h := origin8Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5112 ≤ i) (hi : i < 5163) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) (i-5112) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5112+(i-5112)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt8 (i-5112) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg328 : ∀ k : Fin 3, 5163 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 5218 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (328+k.val)-5163) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 331) : 5163 ≤ seedRef (i) ∧ seedRef (i) < 5218 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-5163) := by
  have h := origin9Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5163 ≤ i) (hi : i < 5218) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh9) (i-5163) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 5163+(i-5163)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt9 (i-5163) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg331 : ∀ k : Fin 16, 5218 ≤ seedRef (331+k.val) ∧ seedRef (331+k.val) < 5274 ∧ seedMask (331+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (331+k.val)-5218) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 331 ≤ i) (hi : i < 347) : 5218 ≤ seedRef (i) ∧ seedRef (i) < 5274 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-5218) := by
  have h := origin10Pg331 ⟨i-331,by omega⟩
  rw [show 331+(i-331)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 5218 ≤ i) (hi : i < 5274) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh10) (i-5218) := by
  simpa only [show 5218+(i-5218)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt10 (i-5218) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5274, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs327 : i < 327
  · by_cases hs326 : i < 326
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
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
    · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin8Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs331 : i < 331
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh11]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State11]
  by_cases h : i<5274
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5274 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5274) hj
    change Sat f (wantedMask (i-5274))
    rw [q]
    exact outGood f good _ hj
