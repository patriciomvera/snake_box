import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x1b94d37036807402200e002800c004, 0xdca69b800c004, 0x13401a005, 0x11404a005, 0x4a015003801680a404c005, 0x26812408a005, 0x2a812408a005, 0x5200d006502c0140092005, 0x35e9ac70a403841b20680338140092005, 0x1b806402e007, 0x2b806402e007, 0x1b38d8566ec1b40b9054828c10c07803200e8030007, 0x5200ce06102480a4032007, 0xa4019c0b60580280124052007, 0x33812408e007, 0xa703380bc0500278128092007, 0x1a16cdd84a01f20b904c81a00ce007, 0x6f5c0a00300100038018008, 0x8c02600b0038010006402c008, 0x9402a00d003801800a4048008, 0x54028c0d005b01c00c005a008, 0x54028c0e205b01c00c005a008, 0x5200b00500248118088008, 0x5200d00500248118088008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x198e0248048014009, 0x16c052009, 0x5802300e004c01840bc05c02c00e006e035011006402400a, 0xb600b, 0xa603300b8050026812808800c, 0x5680b404a00d, 0xa703380bc050027812808c00e, 0xa703380dc05e028013c09400e, 0x13c05e00f, 0x11e00f, 0xb6013, 0x5500b805802a8148088014, 0x4c806402e015, 0x3a815406a015, 0x5580bc05802b814808c016, 0x4c80e4032017, 0x12e017, 0x4c02180b6018, 0x1c906d03601ae0d505d02e01400990490228110018, 0xcc036014009904b0250110018, 0xcc03601700a004c8250110018, 0xcc03541700a004c8258110018, 0x492018, 0x184042019, 0x2080e4052019, 0x2c815c092019, 0x308164092019, 0x3c8164092019, 0x2c00e0030816c092019, 0x3081640aa019, 0x3c81840b2019, 0x35e9ac706b03500b2019, 0x1a6c01d008803c01c, 0xcdd021803c01c, 0x337998d04f027003c01c, 0xcde663c03c01c, 0xb601d, 0xb601f, 0x9f84b02480f805001e20ec074033c1800700260104052020, 0x50018004101f00f0070020, 0xb002000c205e02e01600a0020, 0xb003800c205e02e01600a0020, 0x184082021, 0x146023, 0x1b80bc052027, 0x2a00b6028, 0x19e8cdd86a01e20c90580298148028, 0x4b2028, 0x1c4062029, 0x290067030815c092029, 0x36cc0a303501a4092029, 0x36cc0a303881a80d2029, 0x960152029, 0xd603b01600ad055029011802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0x6e4f4dc14005c82a413206102d810407402d, 0xd6405301e20ed05681840b602d, 0xcc05181c40b602d, 0x4c825812401840a202e, 0x2b80b602e, 0x6b81dc0af055029811c02e, 0xd0a679c35c0be055029811c02e, 0xd0a679c15c02e, 0x2080fc06e02f, 0x82031, 0x9200e2031, 0x2d00b6034, 0x4ca034, 0xd20684c16c036, 0x172039, 0x34dda3f06002e808003a, 0xd3704a410c07e03e01c80d403a, 0xd37690417403a, 0xb603b, 0x17a03d, 0x17e03f, 0xd3703000b6040, 0x4001d80da06082f01740b8056828c118040, 0x2c00e003881840b6041, 0x4081e40c2041, 0x53019806c02e0134094044, 0x5500e805c02c01540a4044, 0x2a8134092045, 0x328134092045, 0x348164092045, 0x18a045, 0xd7a05581ac079033816c0b0046, 0x6b2353614e06701b80b6046, 0x33813c092047, 0x18e047, 0x1a9cd3683200b6048, 0x1a9cd368320184048, 0x1840a2049, 0x3081640aa049, 0x3081640ae049, 0x3c81840b2049, 0x3881a40ce049, 0xd646a6f4299e70a603f41e20ed02e014009a04a, 0xb604b, 0xd646a6c19804c, 0x1840a204d, 0x3881b40ca04d, 0xd646a6c19c04e, 0x4fe04e, 0x1840a204f, 0x3591a6d06603200b6051, 0x1c40c2051, 0xb6053, 0xd7a6b1c1a8054, 0x3081640ae055, 0x3c81840b2055, 0xd7a6b741ac056, 0x3c81840b2057, 0x5801c008003081780b8058, 0x1b2059, 0xba05b, 0xbe05b, 0x37262310f004001c20df06d03601ae0d004902280c005b, 0xd605b, 0x1b930f804001e20e806783340e005b, 0xe605b, 0xfa05b, 0xfe05b, 0x28c11205b, 0xcc6828413205b, 0xcc6838414205b, 0x37261f808003e41d00d806b835417005b, 0x1b605b, 0x1b9308083c41c205b, 0x1b9308083e41e205b, 0x33cc05b, 0x353405b, 0x36ce05b, 0x372a05b, 0x6d981d40e607203800d4060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x4081e40e2061, 0x9241c2061, 0x9601c2061, 0x9741c2061, 0x36cc0ea05181a80cc064, 0x7881c40da069, 0xdb36ce41d406a, 0x1da06d, 0x1de06f, 0xf804001e20ec0740340160070, 0x1fa0f907883a01b00d006682e016a070, 0x7c02000f10770334192070, 0x7c02000f107703a01a0070, 0x542070, 0xa801e2071, 0x1ea075, 0x1b9307c01f80f8078, 0x372610107883040fc07c, 0xde06e4c1f807c, 0x6f041fc07e, 0x202081, 0x38c0e606b033818e086, 0x146087, 0x8b41a00b00500238118088, 0x4001d00e106f03601aa0d00668324140088, 0xd403e41920b805802a4146088, 0xd403a01700b00548298148088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x8b41b40ba04f027012408a, 0x14608b, 0xd603b01780b005682a814808c, 0x33415a08d, 0x33c13e08f, 0x33c15e08f, 0x146093, 0x6a8274132095, 0x2f413a095, 0x6d817c0b805b82c814c096, 0x6d81ec0be05b82c814c096, 0x6b827c132097, 0x492098, 0x3500f907882a4146099, 0x4b824807002e4152099, 0x7c82e4152099, 0x7c82e416e099, 0x7c8304172099, 0x3900f9078832418c099, 0x7c8364192099, 0x7083641ae099, 0x6082f415a09d, 0xf004001c20de06e03601a00a0, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x6b741760a3, 0x1860a3, 0xdeb6b741b40a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x35ea0a3, 0x6e536160a3, 0x37240a3, 0x3fc1f20f407403601920b505802a414c0a4, 0x4b20a8, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x4b824807c83801720a9, 0x4ba0ac, 0x3c41620ad, 0x7883b419a0ad, 0x1820b1, 0xa801e20b1, 0x7c83041720b7, 0x7c83dc1720b7, 0x8841fc0fc07903a81b40ba, 0x8b01fc0fc07903a81b40ba, 0x3fc1de0bf, 0x6a83341920c5, 0x6b833c1920c7, 0x3c41a20c9, 0x3c41a20cd, 0x7083741aa0cd, 0x7e83c41da0cd, 0x3c41a20cf, 0x70837c1ae0cf, 0x7f83c41de0cf, 0x3c41c20d1, 0x7083641ae0d5, 0x7c83841b20d5, 0x3fc1de0df, 0x37ae119, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae155, 0x37ae157, 0x37ae161, 0x45a199, 0x4581a9, 0x4621a9, 0x4421ad, 0x4621ad, 0x43a1af, 0x43a1b7, 0x43a1c7, 0x4381c9, 0x4401c9, 0x4441c9, 0x45a1c9, 0x4601c9, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x3729a6f, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0xdc983e00f005b, 0x1b93d6407c02c014e07883a01c00cd03801840b6058, 0xdc9eb234281c90b005381e40f107503a019a0ba03801840b6058, 0x6e4f5e99bc08c03841b20c904301840b6058, 0x69b81e20e8066832414607903801840b6058, 0x7883a01c00a3030816c0b0049, 0x7883a01820a303801840b6049, 0x8003e41e20e806482e0146099030816c0b0019, 0x7883a01920c105c028c0c205b, 0xd0a679c3580ec055029009a00d, 0xf003c41b00d5068028c0c005b, 0x4041e20a3030816c0a0020, 0x7883a01a00cc05181840b6044, 0x3c41d00d0066031414605b, 0xe403c41d00c9062028c0b604d, 0x3c41d00d9066032414605b, 0x22c0f804001e40f107503a01be0dd06d0340174070, 0x7883a01980c9051816c0ae047, 0x3c41d00cc064828c0c205b]
def ts : List Step := [⟨0x1e20e8066032414605b,85,0x3004a004c0008026005200280140039009c0134025001b019c00c0024012600a20148094814700aa02cc0458146012202900518088013802640a000a20290051408f811a021c045c08b01180288050c07c8090011e021c04f00a001c0030c06400d901b4038407100e301c8039c01d803f007c018c05d80950128024804b01090214037c04d812c025c019006e81340264019409880a100fe027c09a80e5⟩, ⟨0x1bd702d815c0a004d0248118032008,12,0x200140050016005000cc048008702620284083010a⟩, ⟨0x53019805b0280134092005,5,0x1e00040014047807e⟩, ⟨0x6f5c1e20cc038816c0a004d0248118088008,7,0x2a800b806c011e01f80830107⟩, ⟨0x7883a01980a303881800b6046,73,0x10013402d40920035023800640a0007c011002a4037006f02980358045814a025e04c001d80630176025404a0096020c0068012003d025404b0097006401ba00000a5808500ec052401d003f026601fc09a80e5020e037c09a0132013e019404d80450262028401f001d0138039c08000a201c0024807080e2014000c0067012600a4015409480b3⟩, ⟨0x3c41d00cc05181c40c005b,34,0x36008100de02a4007014d011e01f804900a001c400000a5808500ec052401d003f026601fc09a80e5020e037c09a0132013e019404d80450262028401f001d⟩, ⟨0x3c41d00cc05181800b6044,45,0x122022002b809f80ac003c01b0047807e013c036406d810701be026c097006401ba04d00990131014201fc04f8085029204d4072803a008a019401f803e0138039c08000a201c0024807080e2014003c4059014e⟩, ⟨0x3841b20d5051819c0b6046,13,0x13600e40408080808e01ca039c08500df013604d0099009f⟩, ⟨0x1e20e8066028c0c005b,61,0xff01e801cc03e80ad015c02c4090011b023205000a8000e011002a4037006f029e03c4059014e02000270051008f00fc024804f00a001c0038407100e301ce0420097006401ba00000a5808500ec052401d003f026601fc09a80e5020e037c09a0132013e019404d80450262028401f001d⟩, ⟨0x3c41d00e1066028c0b6045,57,0x125021c0268067800b016a01ec015808b001a003002580e900920540053809c012a025807380e6007602ec055810602a20220037000e015201bc0710092014000000a5808500ec052401d003f026601fc09a80e5020e037c09a0132013e019404d80450262028401f001d⟩, ⟨0x1e20e8066028c0b6045,67,0x30806480cd005c00bc08601240134004004e808b016a0260038007a00f60238015813b006c054804400a900dc01bc050012f0260030c06400e201c8039c04b80dd0076018c05d80950128024804b010b0000052c0428076029200e801f813300fe04d4072810701be04d0099009f00ca026c0228131014200f800e8151⟩, ⟨0xf1074033014605b,32,0x1e020807e814202a60544000014b010a01d80a4807f0120007403f0131014200e80228065007e00f8083810801be026c09a0132013e04cc09a80e5⟩, ⟨0x3c41d00e0056828c0e006102d812405a00e,64,0x2601300308047003e0268067801102460438022005c0240048803400ae027802800318094012403e80aa001a003a009001e812a025804b803200dd00ca04c4050803f007c01e00158036021602ec047008800f2022c03d009d016a01ec09d8095012c039c0770054020e037c04d81340264027c09a80e5⟩, ⟨0x25d11683c41d00e005181840b6049,58,0x1e00cd01ae00bc03480d300c401a80aa80230178031402a00ee01da014801f003f025a04ac04f0097026a041c095012c025c019006e80650262028407d0154013000ac01b010b01be026c05d80e4011001e4045807a01ca04d0099009f013a02d403d813b012a0258073810c⟩, ⟨0x12e09201f20f107403801b00d706a828c13205b,9,0x125021c026806780ec01d2049804e80e7⟩, ⟨0x3c41d00e005181840b6049,56,0x2a018402e809a015c033c0920121021a0150077015601da01480ab809d0116022005a807a00f201ec047002b006004ec01b0095012c02ec073813501ca041c08580df013603e80aa001a003a009001e812a025804b803200dd026804c804f80650262028401f803e⟩, ⟨0x19c0a302d8140092007,12,0x1e0208048007e026a039408400df013604d0099009f⟩, ⟨0x2c0079030816c092041,7,0x108035807b0120023c03c0044⟩, ⟨0x3c41d00a3030816c092007,59,0x48004803400c000ac07580cf00c202fc087012201260564095809e0176036406d00970208055000d001d004800f4095012c025c019006e8065007e00f803c009c01d2029c0788044016a0568034013c0166049c05400a602b004c4050810b01be026c09a0132013e039c04a8096⟩, ⟨0x3c41d00a3030816c0b0049,59,0x47009080d8012603f8041008b01f601d00258008011002a4003000700300064071013501ca041806f809b01f4055000d001d004800f4095012c025c019006e81340264027c032803f007c01e004c80e40138039c0598127015002980260049014e056004900a00002056c09880a1⟩, ⟨0x1e20e805181840b6049,38,0x92809a021c0344067808b0056022003d003400f202380ae00b502b401a009e00b301d2049c05380a6015002700ac0095012c04c405080bb01ca039c08580df013604d0099009f⟩, ⟨0x4001e40f107503a01c20da06c035419a0c905d0280110070,14,0x7a80fc020602b8058011f022e045806000bd01ee03e807880b2⟩, ⟨0x10007883a01ae0c705181c00c205b,37,0x580222015c08e8022004602c40100084015a020803980f800ea024003f00da01b6042006f809b026804c804f80fa02a801dc0ae803a008a019401f803e01bc04cc09a80e5⟩, ⟨0x10007883a0146070030816c0b2055,43,0x3b409300ef01d202b8067811f021c045808c00c102be02d401580300116022801b8089012a025809a0132013e02ec073809701f4055003b815d00740114032803f007c0378099813501ca023807880b2⟩, ⟨0x8003c41d00a303801840b6059,58,0x2c8022004603d8010808401e8020807e00ad012602b8058011f0222045808a0115018003dc044016001e202c8048007e013c036806d80e201c6039c04b810801be026c097006401ba04d0099009f0262028407d015400ee057401d004500ca00fc01f00de026604d4072808e⟩, ⟨0x1c907883341920b005181c40b6038,36,0x9e0314077805000280138025004d00360120087010f02300454049009e0140036406d00db007602ec01f803e025804b803200dd026804c804f80650262028409480b3⟩, ⟨0x3c41d00a303881840b6059,48,0x1a602d4015808a006e022007b80c002c4018409f00f000c401a805381290166025404b0131014204b4095809e0176039c04b80dd0216037c04d81340264027c07d015400ee057401d004500ca00fc01f00de026604d4072808e⟩, ⟨0x9f84b02480f805001e20e806783341800700260104052020,5,0xef01da010009400b2⟩, ⟨0x1e20e805181840b6059,73,0x5200a6034007481640090047c087002c022c046004100830180021004000f701300504044008b005600c0022008a011800e00340136016c027004e80f102c202c80b1808e012a025806180c801b2036807200e7012e00ec05d810501be026c096012e00c8037409a0132013e04c405080fa02a801dc0ae803a008a019401f803e01bc04cc09a80e5⟩, ⟨0x2020f105181840b6058,12,0x11a027005c8090011e039c08580df013604d0099009f⟩, ⟨0x6a01f20f107003241600a905181840b6058,30,0xe006000bc03ac0750061005602f8067809000480074047812b013c02ec02280970208042c06f809b00c8037409a0132013e019409880a1⟩, ⟨0x7002a0146098030816c0b003801b80b4052019,34,0x23000400ac000402f80090038009000e804500c602ec04a8131014202500328092012c03a4021808f0120042c06700120062006c08200df013604d0099009f⟩, ⟨0x36c0f907002e41500a304c01840b605801e00b4052019,29,0x67008201a006600f301e401800b4002a002404ac04f00da01b8041008280df0136019006e81340264027c03281310142006c0188061⟩, ⟨0x22d0db03e41c00d005c82c01500a304601840b605801e00b4052019,37,0x5a00b6031c030004100d002f006900d3013005a4030812b013c039004b8105025c019006e8065026202840410084008600c404780900216037c04d8134026404d4072809f⟩, ⟨0x7883a01c00a303801840b6019,78,0x6580600054019c0b40012008200c8034013d027c05a8018812b013c0370082010501f405980908112023a006c024012c025c019006e803b0176036803300c400a8041c02900db021e047806280ed025003a40b3810e024404dc085810801be026c09a0132013e02d409d01310142039c04a809602ca01dc0ae803a008a019401f803e01bc04cc09a80e502a8036407880b2⟩, ⟨0x3c41d00e005181c00c205b,82,0x65002d018400a806300280174022c0af80750178035406a0098005605ac06200c500a803b4029012801d2059c087010c0226043c0910121023a047805a80f1026e04e009d00b2012a024004380960176030c06400d901b6038407100e301c8039c04b81070210042808580df013604b803200dd026804c804f8131014203e80aa007702ba00e80228065007e00f806f0133026a03940b30165⟩, ⟨0x1e20e8070028c0c205b,42,0x69802b027c00c405a806200860294035008602d8023404a8090011e025809880a1025a04ac04f00bb01ce037408580df013604d0099009f00ee057401d004500ca00fc01f00de026604d40728165⟩, ⟨0xf1074028c0c205b,70,0x5c00b701d002bc075005e004e02d0012806d00e2022006000b502bc04e009d00f1016603a40938139014e0298054009902da05980b2807702ba02540478087012c02ec06f00d901b4038807180e401ce025c01d0045007e00f808201080212042c06f809b026604d4072812a025804b803200dd026804c804f80650262028407d0154⟩]
def os : List (Nat × Nat) := [(329,0x1e20e8066032414605b), (330,0x1bd702d815c0a004d0248118032008), (331,0x53019805b0280134092005), (332,0x6f5c1e20cc038816c0a004d0248118088008), (333,0x7883a01980a303881800b6046), (334,0x3c41d00cc05181c40c005b), (335,0x3c41d00cc05181800b6044), (336,0x3841b20d5051819c0b6046), (337,0x1e20e8066028c0c005b), (338,0x3c41d00e1066028c0b6045), (339,0x1e20e8066028c0b6045), (340,0xf1074033014605b), (341,0x3c41d00e0056828c0e006102d812405a00e), (342,0x25d11683c41d00e005181840b6049), (343,0x12e09201f20f107403801b00d706a828c13205b), (344,0x3c41d00e005181840b6049), (345,0x19c0a302d8140092007), (346,0x2c0079030816c092041), (347,0x3c41d00a3030816c092007), (348,0x3c41d00a3030816c0b0049), (349,0x1e20e805181840b6049), (350,0x4001e40f107503a01c20da06c035419a0c905d0280110070), (351,0x10007883a01ae0c705181c00c205b), (352,0x10007883a0146070030816c0b2055), (353,0x8003c41d00a303801840b6059), (354,0x1c907883341920b005181c40b6038), (355,0x3c41d00a303881840b6059), (356,0x9f84b02480f805001e20e806783341800700260104052020), (357,0x1e20e805181840b6059), (358,0x2020f105181840b6058), (359,0x6a01f20f107003241600a905181840b6058), (360,0x7002a0146098030816c0b003801b80b4052019), (361,0x36c0f907002e41500a304c01840b605801e00b4052019), (362,0x22d0db03e41c00d005c82c01500a304601840b605801e00b4052019), (363,0x7883a01c00a303801840b6019), (364,0x3c41d00e005181c00c205b), (365,0x1e20e8070028c0c205b), (366,0xf1074028c0c205b)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 329 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x27d133093e49a24b924c8f847823911a88d2468233110c87042a20890308104001f10efc74a3951bb8d5c69e3361930c385e22ec1610aa44f425912288d4456227111088443421910587c83a61c50df86ec35c19c0cd865432812f09604702360e8071021c02e009 else (if page<2 then 0x5702a2d4f6a71533298d4c2a5b52a2939486a2b512a889438a08501a8093ee9f54e4270d33e98e4c5a5ed2208fb47ba35119a88642ca0b101c8043e19ef4f647b13cd9e68eea7733aa9cf0e747363959c04dd66d63681aa4d28689332988cb7455329a94d0a3a509 else 0x75e3ae5d70ea57413919c34e14706b825beadee6eab701b70dae6d2b66daf6d736ad351d9c6cde66eb371980cab654b2158c2c5f62d31658acc53629313188ec44621b10187ec3c61bb0cd83cc1a60cafb97b0bce5e52edd766bb05d0adf96ecb485a2ad095e0ae8)) else (if page<4 then 0x952ca8253d298949ca464e324e91747a63871c08cc465e2d916a8a544f227711a88bc43a20d0b285842be15d0ab854c2a214d0a5852428e1450a084f4276139077823c0be05302580fc072025011805bff9f9cfbb7dcbe85f2cf6a7ab3d39e5af14782bbf5daced1 else (if page<5 then 0xb925c86e2770eb85dc16e07702b80dbe6aa3550aa7d53aa97546aa15506a8153fa9f54f2a33516a88543ea11507a8353da9eb4f4a79d3ca9e34dda6e536e9b54a2a50d27e93d49da4bd1d28c5461a2ed1568a94429fecf927bb3d09e4cef275335597b4afe5772ab else 0x1738b9b5ccae6372cb94dc9ee4d725))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 54, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 310) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg310 : ∀ k : Fin 5, 5841 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 5899 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (310+k.val)-5841) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 315) : 5841 ≤ seedRef (i) ∧ seedRef (i) < 5899 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-5841) := by
  have h := origin8Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5841 ≤ i) (hi : i < 5899) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-5841) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5841+(i-5841)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-5841) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg315 : ∀ k : Fin 14, 5899 ≤ seedRef (315+k.val) ∧ seedRef (315+k.val) < 5945 ∧ seedMask (315+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (315+k.val)-5899) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 315 ≤ i) (hi : i < 329) : 5899 ≤ seedRef (i) ∧ seedRef (i) < 5945 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-5899) := by
  have h := origin9Pg315 ⟨i-315,by omega⟩
  rw [show 315+(i-315)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 5899 ≤ i) (hi : i < 5945) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-5899) := by
  simpa only [show 5899+(i-5899)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-5899) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5945, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs310 : i < 310
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs315 : i < 315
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
theorem osLen : os.length = 38 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 38, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<38) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<38) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State10]
  by_cases h : i<5945
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5945 < 38 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5945) hj
    change Sat f (wantedMask (i-5945))
    rw [q]
    exact outGood f good _ hj
