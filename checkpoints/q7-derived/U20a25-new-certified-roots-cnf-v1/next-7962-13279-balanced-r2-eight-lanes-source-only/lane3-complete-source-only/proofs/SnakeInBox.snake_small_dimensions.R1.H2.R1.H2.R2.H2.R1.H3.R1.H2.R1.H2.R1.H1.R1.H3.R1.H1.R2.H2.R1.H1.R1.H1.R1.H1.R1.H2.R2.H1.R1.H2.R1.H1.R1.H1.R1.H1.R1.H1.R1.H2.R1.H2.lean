import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0xdebe6884cc24a0508064022005, 0xa404a005, 0x4a00e20680248104052005, 0x5c01e007, 0x6f5c1c206101c00c004001f00c8050022007, 0x4600b00380100064028007, 0x3380a404e007, 0x6c841f008003b01d00b00410100064028008, 0x4a00d00380148098048008, 0x4a00ee06701c00a4048008, 0x46012605800c8044014009, 0x930148064014009, 0x9302480a4014009, 0x112009, 0x69bb3a200b, 0x34d800b, 0x23802000e806802800c, 0x4700b803c010007402800c, 0x11a00d, 0x4780bc03e010007c03400e, 0x1976076034019a0bc05802b41480a00450220058010, 0xcbb6524120010, 0x65d8120010, 0x2080c4052011, 0x1a6c02080e8062011, 0x388104062011, 0x126013, 0x4700b803c0100074034014, 0x74032015, 0xea015, 0x4780bc03e010007c034016, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x104072019, 0x1a6c0a0024010004101f00f0074019, 0x364409303081680b2019, 0x3c81840b2019, 0x1d807c03a01b, 0x2d807c03a01b, 0x2d80ec03e01b, 0xcd106701780a004d025011801c, 0x668813801c, 0xa002000c204101f00e006001d, 0x10407a01d, 0x30817409a01d, 0x3e81840ba01d, 0x30810404201f, 0xbf02000fe07d03b016c07c01f, 0x37560fe035818408201f, 0x3f81840be01f, 0xa004a00e2067030810407c03801800a404c020, 0xa0020008203e01e00e0060020, 0x14003c81d40b204101f00e0060020, 0xa001f40c204101f00e0060020, 0x34d814003c81c408203e01e00e8070020, 0x4a00d003801800a404c024, 0xea025, 0x14a025, 0x1bc0ce027, 0x1dc0ce027, 0x14e027, 0x1a6c0e004001820be05e0280122028, 0xd376744150028, 0x69b0150028, 0x2080c405a029, 0x2080c405e029, 0x34dd9d102080e8062029, 0x388104062029, 0x104072029, 0x34819c092029, 0x6dfb6460f003c81a40cc029, 0x3c81a40ce029, 0x152029, 0x10007e83d01e20e506e02f01740b0057023011402c, 0xcff674415802c, 0x7602d, 0x15a02d, 0xd2167fc15c02e, 0x1babcd1030417a06102080f8070030, 0x1a6c0388104074031, 0x60810407a031, 0x162031, 0xff07e03e41b20be05d02dc126036, 0x8742020e605f02dc126036, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x6eaf6460fc07502000f20720320160082038, 0x12505e00f2074034019c0b0038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x608204082039, 0x10407a03b, 0xbf02000fe07d03b017807c03b, 0x3e81ec0b603b, 0x3f81f40f603b, 0x1a4006082c415203b, 0x17603b, 0x5f010007d03d01d00b803c, 0x1f408203d, 0xea03d, 0x17a03d, 0x5f810007f03b01b80bc03e, 0x494040, 0x37560fc04001cc0b8041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x6082c4142041, 0x6082f4142041, 0x6082fc142041, 0x808304142041, 0x6082f4162041, 0x808304162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0xd4e69b4190048, 0x6a68190048, 0x6b1819804c, 0x2f008003c81d80d0058, 0x7081840ba059, 0x7081840be059, 0x7082040c2059, 0x1b2059, 0xdeb83a412605a, 0xe605b, 0x6eaf3440c105e82000d6061, 0x708374142061, 0x7083641a2061, 0x7083741a2061, 0x7083741b2061, 0x8083841b2061, 0x8083841ba061, 0x6d4b6460ea03901a80cc064, 0xda76c840cc064, 0x1ca065, 0x3f81c40de067, 0x3f81e40ee067, 0xd9183c81d40e903c01c80e006a, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36f9b4d07803a80e006a, 0x1b5107803a80e006a, 0x1b2307c03a80f006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6deb64206a, 0xe606b, 0x69bb3a206b, 0x34d806b, 0x1de06f, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0x1b7d07c03c80f0072, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xea073, 0xee073, 0xd926b1c126073, 0x6c88126073, 0x6d40126073, 0x1f40f2075, 0x3755b7b07c03c80fa075, 0x1ea075, 0x1ee077, 0xdd56c841f0078, 0x1f2079, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x34c0e605702a014e086, 0x126087, 0x6401a00b00500244118088, 0x7402f01700b005682a414009d04d0250122088, 0x3300b80500264126088, 0x1c80e303a01cc0d80648310126088, 0x4001d00c105f02f01700b00548290140088, 0x6a01d00b805802a4148088, 0x6482a4122089, 0x8901d40c105f82dc15808a, 0x43a0ea06082f415c08a, 0x12608b, 0x8841d80bc05802b414808c, 0x3b415a08d, 0x4001e20ec07403841820be05e02e0140091, 0x708304142091, 0x6082c4152091, 0x708344192091, 0x7883841a2091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x3300f90708280132093, 0x136093, 0x8003c41d00e5070834017c0b8058029013a093, 0x10007a02f81780b80580290140093, 0x166093, 0x11084001fa0e506e02f0170093, 0x4420e907282f0170093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x3640093, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x7c83841b2099, 0x49609a, 0x70830414209d, 0x30417a09d, 0x7e83841ba09d, 0xe004001820be05e02e01600a0, 0x3941520a5, 0x39415a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x1ea0a5, 0x5b82bc1520a7, 0x2c415e0a7, 0x3bc15e0a7, 0x7883041620a9, 0x7483941920a9, 0x7c83a41ca0a9, 0x15e0ad, 0x7f02000fd07d03941780ad, 0x4941fa07f03ec1b40ad, 0x1a6ece8830417a0ae, 0x6082fc16e0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x1b50d9187e02000f907403601700b7, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x7f02000fd07a03b01b80bc, 0x3f41820bd, 0x4940c0, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x3b41ca0c5, 0x3d41ca0c5, 0x7883a41ca0c9, 0x9984940e0, 0x1ce0e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x3d41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x410119, 0x420119, 0x42a119, 0x37ae119, 0x41211d, 0x37ae11d, 0x37ae11f, 0x422129, 0x37ae129, 0x428141, 0x432141, 0x37ae141, 0x410179, 0x428179, 0x430179, 0x37ae179, 0x41217d, 0x37ae17d, 0x37ae17f, 0x45a191, 0x438199, 0x440199, 0x44a199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x44819d, 0x43a1a7, 0x4401a7, 0x4381a9, 0x4401a9, 0x44a1a9, 0x4521a9, 0x4581a9, 0x43a1b7, 0x4401b7, 0x4621b7, 0x4401c1, 0x4501c1, 0x4581c1, 0x43a1c7, 0x45a1c9, 0x4401f1, 0x4481f1, 0x4521f1, 0x4601f1, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x43a1fb, 0x4381fd, 0x4601fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x34d9a41, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3699b21, 0x364bb23, 0x36f9b23, 0x37adbab, 0xe805f02dc1600a90530290126036, 0x7282dc12603f, 0x7e02000f907283841920b8, 0x8741f00e605b8298126036, 0x4420fd07282e0148093, 0x7e02000f907403941b00b8, 0x37afb22133024c0c203e01d807c03a011, 0x1b22080039416e09303080d803e018, 0x8003d01e20e807283401780b70580290140093, 0x4001f20e506c02dc152093, 0x34d80e805e82dc1600a9052024c06c02c, 0x1b22080039416e093030812406c01f, 0x1f9080039416e0a80528280126036, 0x1bd7070818408202000e8068032008, 0x1b2208003e41ca0b7049818406c01f, 0xd360460126058010007c032008, 0x36440f8072824c0c2030014809003e019, 0x6c882000e505b829414009303080d805201f, 0x36440f8072824c0c203e01d00a403e019]
def ts : List Step := [⟨0x6f5f64410007c03941c20c905b829014009303080a403e019,66,0x3080ae0160042800580f502b4000c06581020188000406e8090002e0014016008b008c006402a0020002a057c04a803600540278055807f00fc00980138161023e046008a81130220034806a00b2017c02d007a00fc020e023001880a50134050c0a2014700480034008814a0298034c030016402a601ac06d80ca⟩, ⟨0x364410007282dc14009303080d805201f,41,0xb007601f002d811a0228043c087004a02c2022c013806d012a02ac04f815102ca058c00680d201a8041c046003102060164052809a00220528012015900d6036c065007a02ba05300698160⟩, ⟨0x6eaf34414007283841700a4050024c10006101f00e0060020,16,0x250035406c00de021400b00570051005a00e006300cd00d603f006d80ca⟩, ⟨0x1b220a004001f00e507083241700a9050024c0c205901f00e8040019,39,0x40007800b8027204dc09b012d025e04ac05d00bb01880240012805200a601500b380ab00fe009c04000d401f8041c08200a5013405100a3814a0298034c012006b01b6032807000e9⟩, ⟨0x6f5f64410007282dc14009303080e806c01f,67,0x4c017801e005c01ec0160016016c013c08400bc01ae010000a00bd016a039409a012002aa04b4097012f025804ac05d00c40186005c006000f02c205a008c01120220031806680b2017c02d007a00fc020e04100a9803100d6040c02c80db019400440a18144028e05640b000e001d201080b3014a00f405740a600d3⟩, ⟨0x1bd6d9108502000e5070832416e0a9050024c10007902c00e8040019,36,0x2b403ec04e00c4018602b401c8025014e02a4034005c0234045807e01530142009003580db01940380074808b012a027c0a880d2014a041c04d014a0298034c06a008c⟩, ⟨0x364410007282dc14009303080e806c01f,76,0x72024808b80f00236042002e00d70150019c05e80ad01ca04e40ab0155025a04b009580ba0188030c00b800c001e0584087816a0116009c03680950156027c0a88169018c033406900b2017c02d00a700f401f8041c046010402a600c40818059014202940088097013403500a18144028e00900ac806b01b603280b000e001d201080b3014a00f405740a600d3⟩, ⟨0x36f9a6c08003d01d40e807083241780b705802a41480a0049818406201c,32,0x36024800c00f0010c02ec06000d5005602e805e0128027004b006600d801ae02f806300cd029c035003580f401f8036c065009a028600b00a20147⟩, ⟨0x1bd7d9104001f00e507083241780b7054828012606101d807c032008,38,0x330062015c0428054816c02be00d8015009e015601fc03e8026004e058406900d4020e054c01880a500480380074806000d6019007e00db019405200a5014c01a6044008c011e⟩, ⟨0xdebec882000f807283841920bc05b82a414009303080ec03e019,45,0x120050007801600d5010e005005c00bf0202042009b80d7024e04d805e012d025e04b009580b90174003c0b68112017c031806680f4020e0410018806b0288051c07000e900c803f006d80ca029005280a600d3⟩, ⟨0xdeb6ea42000e505e02dc1600a4050024c0f2075,22,0x7680ec017803d40a10140015a033006c00d901ac029c05480d0017c031806680f401f8036c0650107⟩, ⟨0x1b22080039416e0a0049818406c01f,73,0x6300cc00c0056802c015e055805b00bc01ea04b40960017017202e8006000f02c2043c08e811a023201700b7808b004e01b404a80ab013e05440b7015c00c80180027016b01d203800210166018c034805900be016803d007e0107011800c408180590142029406a0148013400440a18144028e0528012015900d6036c065007a02ba05300698160⟩, ⟨0xd9109981f00e5049818407c02900f8074032011,27,0x458087802d000e009c03680000156000c0a8816202b000640b2001c017c0350018801102940530069802400d6036c065001e⟩, ⟨0x1bd7d91099814209303080f803e019,26,0x3001a00000560001001c017c00c4008802400d600600610143003c00b006e010301f8036c0650144028e05280a600d3⟩, ⟨0xd360460126058010007c032011,3,0x5840060011⟩, ⟨0xd9104001ca0b7049818406c01f,72,0x980050056809c0024029c054801b00500194027005c005a009408d01160222043c08681730116009c03680950156027c0a8817201ca054807480e0008405c400f002e0058006004200dc018401c4038007202e0058003d015d0048056405f00d201f8041c0460153006201ac081805901b6032805080a501a802680a18144028e05280a600d3⟩, ⟨0x36440fe07e03e01ca0e104982000c203e014807c03a019,32,0x11c022c0048027012a02a0055809f015a02bc0a8815f0050059000680d2020e0230018806b01b6032805080a50022025c04d014a0298034c06a001e⟩, ⟨0x1bd7d91038412606100f8074032008,12,0x4c00a40b0815f022000c403580db019405280a600d3⟩, ⟨0x6c881ca0b7049818406c01f,62,0x4700090116009c04a80ab013e02bc0a88176001e02e808300a901ac03800210175003c008c01600c801aa04ac093012101fc022404400ff00ac03f403a807700f001cc0588174028802680a3814a0142053005280d3018c033406900d401e803f0083808c0208054c018806b0206016406d80ca⟩, ⟨0x6c8f4d810007c83941c20b7050024c0c2018,29,0x460122014404100cf010204140238157008404f80ad8124024403680648023028802680a3806b01e803f006d80ca02a605440858107⟩, ⟨0x8003e41ca0b7052828012606101b00a403e018,50,0x1e800a001c01a80240010006801bc0450144016000cc01180f60154036803c80f802ae05500af00e2007803d007e008c0296053406881530218045408f81510216041c08480a4029805280bc010300b2053c0bb804b008e01ac06d80ca⟩, ⟨0x6c8f34410007c83941c20b8052028012607203080f8052018,26,0x488083020a0118037015700a202b809f00d702ac049009100da0192008c06300cd01f8042c0838109008e01ac06d80ca⟩, ⟨0x10007c83a01ca0bc05b828012606101b00a403e018,63,0x2440788054011a026c016806a006801bc01080b001aa03d80550085010e03e00798145028c046008f804700d60228046010c02a2042c04b0099028805e80a9814b029a034408380a0014805300a50178029e05dc0690138027804a006c00c90244035c08480cd01e803f00bc80c60206016406d80ca⟩, ⟨0x8003e41ca0bc05b828012606101b00a403e018,51,0x40004006a0118047817b009001e40aa013c01ae007005f00c6019a03480188115023002b0084804700d600400450099028805e80bc815301e803f00a5814d01a202900a6014a02f0040c02c80db0194053c046010c02a2042c0bb8107⟩, ⟨0xdd5e6901f80f906c82f81740b704e024c0c203c01d80d803e018,21,0x1f00cc00740318028006002c0010805501b400c40818059022404780a8806e015c01ac06d80ca⟩, ⟨0x4001f20e505b828012606101b00a403e018,65,0xc501e2005c073802200ae032409d0132024a04f409f815702fa023c0488045008c006401c00ae01dc01d003b00f901ba03ec034817c013205100bd0179008e031c06680d2016402f805a00f401f805140a3014b029a03440a9803100d604600a8810b020e02b0052014c029405e0081805901b603280a78177⟩, ⟨0x2000f907282dc14a0a004980d8050018,19,0x8c06d014401ee01040af00e001c403d007e014b029a0344083810300b2036c0650109⟩, ⟨0x8003e41ca0bc05b828012606101c00d803e018,60,0x2b4024402a008d005a01a801a006f004202c006a80f60154021404380f802b603a804500410132051001180c9025004f009100d801ae0318066806b01e803f00460145028c052c0a680d102a6043008c011f02a2042c0838109014805300a501780206016406d80ca029e05dc0bf817e⟩, ⟨0x1bab08003e41ca0be05b828013209304001f406c01f,24,0x6402c004080f60154055c02c013e0260049009080da0192031c06680f401f8054c081805901b6032808f8151⟩, ⟨0x4001f20e505e82dc14009303080d803e018,25,0x15201ca03a807700410288008c0c0806e015c01d003b00fb00d603f006d80ca02960534068810b02ee041c0bf817e⟩, ⟨0x2000f907282dc14009303080d803e018,53,0x15a01d00244046806a006802c007b00aa010a03e00ad80ea0114010404c81440046032402f813c0244060006b818202fe05f8052014c029405e008480c6019a01ac07a00fc0118052c0a680d102a6040c02c80db0194053c086011f02a2042c0bb8107⟩, ⟨0x1b2307c03c81d4078,4,0x130025004f0150⟩, ⟨0xd9184001f00e807283641780b70528280132093039018406c029,43,0x12402500f201cc002807380b3007e003c0aa80b7028204e0095012201f4033802d0087010002d007a00fc011804100818059022a0544085806d0308041c025804700d6036c06500e40078038c05000d2⟩, ⟨0x6642000f807282f016e0ac0540280126036,18,0x7300df016602f009a81550252048c0920121016802f807a00fc01b603280838104⟩, ⟨0x364610007c03a01ca0bc05b8294140099049818406c029,22,0x2e80a30144061404000c8030c038407a00fc02380544085806d0308041c069004b008e01ac06d80ca⟩, ⟨0x364610007403941c20bc05b82c01480a004c824c12208003c81c80e0038,21,0xc8024a020009d805a01e00428084015a018a027405000d200d603d007e00db019402300858107⟩, ⟨0x6c8f34410007c03a01ca0bc05b828013209303080d8052020,39,0x4280ad006c018a01f4049805d014c028c05100980310005c023001900a8059c0c380b2017c02d007a00fc02a6040c02c811802380544085806d0308041c069004700d6036c0650143⟩, ⟨0x36479a208003e01ca0bc05b828012606101b00a4040018,35,0x3bc05980df00a80554099812a02ce035806780e2020c062401180b4018c033407a00fc0208054c081805902300544085806d0308041c069004b008e01ac06d80ca⟩, ⟨0x364610007283641780b704981e40e40680338184070036,26,0x7a80b000b004c404700aa019c01f002d00870100031c06680f401f80230081805902380544085810700da01ac06d80ca⟩, ⟨0x364797608003b01d00e507082f016e0a004982000f20720350160052020,31,0x304048801701ea011800c80b0006c0238034007c00b802c805f00b401e803f00a981180238011c03580db01940128045008c021805440858107⟩, ⟨0x6f5c100079033816408203e01800a4048020,9,0x5e007c00dc01d011502300470023804a⟩, ⟨0x6c8c2000f807403941780b7052828012606101b00a4040018,51,0x3bc02800c1009a024400b80440086011800c818d031800880c380e101c600f005900be016803d007e0149028a05180a9810300b201b40c200d200d6036c065008a014805300a50147029e02640a2018a02960534068808c021805440858107⟩, ⟨0x33210007c03941780b70540280126036,8,0x16603ac0aa8129030c048405a0104⟩]
def os : List (Nat × Nat) := [(357,0x6f5f64410007c03941c20c905b829014009303080a403e019), (358,0x364410007282dc14009303080d805201f), (359,0x6eaf34414007283841700a4050024c10006101f00e0060020), (360,0x1b220a004001f00e507083241700a9050024c0c205901f00e8040019), (361,0x6f5f64410007282dc14009303080e806c01f), (362,0x1bd6d9108502000e5070832416e0a9050024c10007902c00e8040019), (363,0x364410007282dc14009303080e806c01f), (364,0x36f9a6c08003d01d40e807083241780b705802a41480a0049818406201c), (365,0x1bd7d9104001f00e507083241780b7054828012606101d807c032008), (366,0xdebec882000f807283841920bc05b82a414009303080ec03e019), (367,0xdeb6ea42000e505e02dc1600a4050024c0f2075), (368,0x1b22080039416e0a0049818406c01f), (369,0xd9109981f00e5049818407c02900f8074032011), (370,0x1bd7d91099814209303080f803e019), (371,0xd360460126058010007c032011), (372,0xd9104001ca0b7049818406c01f), (373,0x36440fe07e03e01ca0e104982000c203e014807c03a019), (374,0x1bd7d91038412606100f8074032008), (375,0x6c881ca0b7049818406c01f), (376,0x6c8f4d810007c83941c20b7050024c0c2018), (377,0x8003e41ca0b7052828012606101b00a403e018), (378,0x6c8f34410007c83941c20b8052028012607203080f8052018), (379,0x10007c83a01ca0bc05b828012606101b00a403e018), (380,0x8003e41ca0bc05b828012606101b00a403e018), (381,0xdd5e6901f80f906c82f81740b704e024c0c203c01d80d803e018), (382,0x4001f20e505b828012606101b00a403e018), (383,0x2000f907282dc14a0a004980d8050018), (384,0x8003e41ca0bc05b828012606101c00d803e018), (385,0x1bab08003e41ca0be05b828013209304001f406c01f), (386,0x4001f20e505e82dc14009303080d803e018), (387,0x2000f907282dc14009303080d803e018), (388,0x1b2307c03c81d4078), (389,0xd9184001f00e807283641780b70528280132093039018406c029), (390,0x6642000f807282f016e0ac0540280126036), (391,0x364610007c03a01ca0bc05b8294140099049818406c029), (392,0x364610007403941c20bc05b82c01480a004c824c12208003c81c80e0038), (393,0x6c8f34410007c03a01ca0bc05b828013209303080d8052020), (394,0x36479a208003e01ca0bc05b828012606101b00a4040018), (395,0x364610007283641780b704981e40e40680338184070036), (396,0x364797608003b01d00e507082f016e0a004982000f20720350160052020), (397,0x6f5c100079033816408203e01800a4048020), (398,0x6c8c2000f807403941780b7052828012606101b00a4040018), (399,0x33210007c03941780b70540280126036)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 357 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2b915b8ada5462a294989d84de26e936899a4c926012ec96448f244121090247523790dc85842b20290087da3e91e58f247683721b50d7066e32e1810c005e42d21688b0c4e826c11608a043c21d0fd07383961ca0db86b83341680ab85442980f8074822c00a003 else (if page<2 then 0x495a49d24a91f432a0550267c83e39f18f867c13df9ef8f7a7bb3d61eacf547a83cd1d38e927463a11cf4e667303949c94e447213841c10dfc6f837b1bacd666a63511a78d3a66d32d995cc8062830b9810bea5f32ee175cbaa5cd2e51708b7e5b52d996c8b605a6 else 0x5fe2f8d7babdc5d6ae2170ab785bbadd16d8b295622ac154aaa2550aa7953aa8053d29d54e4a6f53629714b6a5a52c295d4aaa52528a931480a3f51da8bd45aa2250f2871436a18509a84541ca0c505a7e13e69dc4e126c935a9ab4d4a69934a9a34cb2519278932)) else (if page<4 then 0x7893c45e20f0c7773ba5db4ed07663b19d7ceb775b3a5dd24e9173cb9c1ccae5c72ab8f9c64e25705381dc00df36f937c5bd0de46db3645b0ed846af35399ccce367133859c0cdc66cb35d9accd5666b331996cc165cb2dd966cb165732b1936c9464331fd8f8c21 else (if page<5 then 0x8fec7f23f71f98f8c7be3dd1ed8d4467a32d1958c9c62e30f1868bf45f62f917b8bd45d62e91648b1c58a2b715a8ac455e2ad14f89944ae24d11e88ec4722330b585a42ce13709884442060f907483941c60df028813c04a02300f806c0320170097fb3d91e70f37 else 0x12ac955caaa5512a7952ca8e53f29c94d4a6252328493ec98e4c125f92bc93e48923b91cc8e245b22c91548a244f226910c87e43921b90cc8264091fe))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4677 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4677 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4677 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4677 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4677 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 18, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4677 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 338) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg338 : ∀ k : Fin 5, 4677 ≤ seedRef (338+k.val) ∧ seedRef (338+k.val) < 4730 ∧ seedMask (338+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (338+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 338 ≤ i) (hi : i < 343) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg338 ⟨i-338,by omega⟩
  rw [show 338+(i-338)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg343 : ∀ k : Fin 14, 4730 ≤ seedRef (343+k.val) ∧ seedRef (343+k.val) < 4781 ∧ seedMask (343+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (343+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 343 ≤ i) (hi : i < 357) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg343 ⟨i-343,by omega⟩
  rw [show 343+(i-343)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4781, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs338 : i < 338
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs343 : i < 343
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
theorem osLen : os.length = 43 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 43, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<43) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<43) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3]
  by_cases h : i<4781
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4781 < 43 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4781) hj
    change Sat f (wantedMask (i-4781))
    rw [q]
    exact outGood f good _ hj
