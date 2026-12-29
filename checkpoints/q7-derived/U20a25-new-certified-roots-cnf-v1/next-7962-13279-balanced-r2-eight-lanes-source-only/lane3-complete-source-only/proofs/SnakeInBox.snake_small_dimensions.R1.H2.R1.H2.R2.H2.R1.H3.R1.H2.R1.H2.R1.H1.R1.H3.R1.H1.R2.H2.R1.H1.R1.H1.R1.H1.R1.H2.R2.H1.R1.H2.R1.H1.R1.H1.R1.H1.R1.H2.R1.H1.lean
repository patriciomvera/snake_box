import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0xdebe6884cc24a0508064022005, 0x47007602000f8074022005, 0x37ae09802e016008202000e8064028005, 0x6a702300c805401840b004101c0064028005, 0xf804401e007, 0x4600b00380100064028007, 0x47823003e01d80e004001f00e806402c007, 0xf806402e007, 0x4600b00380100064028008, 0xcd1046013005801c0080028008, 0x4a00d00380148098048008, 0x930148064014009, 0x2480a4032009, 0x112009, 0xdeb824c0d0030014808003200a, 0xcd1046013009302c012403e00a, 0x6f5f3a009804981c40d006102c012407000a, 0x1a00b, 0xd3702a005000b, 0xd600b, 0x1a6e05d02b815800b, 0x69bb3a200b, 0x34d800b, 0xdd5e6881820bd030808002800c, 0x4780bc03e010007c03400e, 0xcbb6524120010, 0x65d8120010, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x34dd9d102080e8062011, 0x126013, 0x4700b803c0100074034014, 0x4700b80410100074034014, 0x74032015, 0xea015, 0x2f011804001e40ce05801c0080032016, 0x19a404e0260038018, 0xcd265dc130018, 0x6688130018, 0x104072019, 0x308164092019, 0x3c81840b2019, 0x132019, 0x1d807c03a01b, 0x2d807c03a01b, 0x668813801c, 0xa002000c204101f00e006001d, 0x10407a01d, 0x3e81840ba01d, 0x30810404201f, 0xdd585f81fc079035818407c01f, 0x37560fe035818408201f, 0x30817c0b601f, 0x3f81840be01f, 0xa004a00e2067030810407c03801800a404c020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x34d814003c81c408203e01e00e8070020, 0x6bdb58f9a204e026012607d03080f0070020, 0x7a025, 0x14a025, 0x1bc0ce027, 0x14e027, 0x34dc0a801d00b8058028, 0xd3702a00d6028, 0x34dc0ba05702b0150028, 0xd376744150028, 0x69b0150028, 0x2080c405a029, 0x34dc09002080e8062029, 0x34dd9d102080e8062029, 0x1a6c02080e8062029, 0x388104062029, 0x104072029, 0x3c81a40ce029, 0x152029, 0x1a6ece880e805c02c, 0x34dd9d106082f407402c, 0x1b406202d, 0x15a02d, 0x1bc06202f, 0x15e02f, 0x60810407a031, 0x162031, 0xff07e03e41b20be05d02dc126036, 0xdb02f81700b7059029812c036, 0xdb03d81700b7059029812c036, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x1ac707e03e01d40e104982000f40740390184078038, 0x6eaf6460fc07502000f20720320160082038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x6eaf6479a210e03941b00b8052028012608003c81c80c2038, 0x5e010007903b01d00d0038, 0x1e4082039, 0xbf02000fe07d03b017807c03b, 0x3e81ec0b603b, 0x3f81ec0b603b, 0x3f81f40f603b, 0x5f010007d03a01b00b803c, 0x5f010007d03d01d00b803c, 0xea03d, 0x17a03d, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01b80bc03e, 0x2fc08003f81cc0bc03e, 0x5f810007f03d01d80bc03e, 0x494040, 0x37560fc04001cc0b8041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37560fc04001e40d6041, 0x6082c4142041, 0x6082f4142041, 0x6082fc142041, 0x6082f4162041, 0x6082fc17a041, 0xd4e69b4190048, 0x6a68190048, 0x3c81840b2049, 0x3c81a40ce049, 0x35edac706b03500ac054, 0x3c81840b2055, 0x3c81840b2057, 0x2f008003c81d80d0058, 0x7081840ba059, 0x7081840be059, 0x35edac704981e40c2059, 0x7082040c2059, 0x1b2059, 0xdeb83a412605a, 0xd926bdc1b405a, 0xe605b, 0x1f80ea04982000e605c, 0x13309280be05d, 0x1ba05d, 0x708344142061, 0x708374142061, 0x70837c142061, 0x7083641a2061, 0x7083741b2061, 0x6d4b6460ea03901a80cc064, 0x1ca065, 0x1bc0d2067, 0x3f81c40de067, 0x1dc0de067, 0x3f81e40ee067, 0x1d2069, 0xd9183c81d40e903c01c80e006a, 0x36460f007501c80e006a, 0x69bb3a206b, 0x1da06d, 0x1de06f, 0x36fdb2307503a4152070, 0xdbf6c8c1e0070, 0x6dfc1e4072, 0xea073, 0xee073, 0xd926b1c126073, 0x1f40f2075, 0x1ea075, 0x1ee077, 0x1f2079, 0x9281f607b, 0x6eac1f807c, 0x6eac1fc07e, 0x6520114086, 0x34c0e605702a014e086, 0x126087, 0x4001d00c105f02f01700b00548290140088, 0x6a01d00b805802a4148088, 0x6482a4122089, 0x4420ea05d02b815808a, 0x8901d40c105f82dc15808a, 0x43a0ea06082f415c08a, 0x12608b, 0x708304142091, 0x708344192091, 0x7883841a2091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x136093, 0x8003fc1f20f407302f81780b70540290140093, 0x10007a02f81780b80580290140093, 0x4380fd07282e0148093, 0x23107502f415c093, 0x166093, 0x11084001fa0e506e02f0170093, 0x4420e907282f0170093, 0x7f41fe0fd07883a01ca0de06082f8170093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x708304142099, 0x49609a, 0x70830414209d, 0x30417a09d, 0x7e83841ba09d, 0xe004001820be05e02e01600a0, 0x13309281b20a1, 0x3941520a5, 0x17a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x5b82bc1520a7, 0x7482c41520a7, 0x2c415e0a7, 0x3bc15e0a7, 0x7883041620a9, 0x7483941920a9, 0x7c83a41ca0a9, 0x36fdb2307c83a81d20a9, 0x1a6ece882e815c0ac, 0x7f02000fd07d03941780ad, 0x30417a0ad, 0x4941fa07f03ec1b40ad, 0x7e83b41ca0ad, 0x1a6ece8830417a0ae, 0x6082fc16e0af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x30417a0bb, 0x7f02000fd07a03b01b80bc, 0x7f02000fd07d03d01b80bc, 0x3f41820bd, 0x4940c0, 0x7c83841b20c9, 0x7883a41ca0c9, 0x3ec0fe07c03dc1cc0d6, 0x9984940e0, 0x1ce0e5, 0x7c83c41d20e5, 0x3d41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3e41ea0e5, 0x3f41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x37ae129, 0x37ae141, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x440199, 0x45a199, 0x44819d, 0x4401a7, 0x4381a9, 0x4401b7, 0x4501b7, 0x4621b7, 0x4401c1, 0x4581c1, 0x4401f1, 0x4521f1, 0x4401f7, 0x4401f9, 0x4501f9, 0x4601f9, 0x43a1fb, 0x4601fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x34dd9bb, 0x34d99d1, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x37adbab, 0xe805f02dc1600a90530290126036, 0x7282dc12603f, 0x7e02000f907283841920b8, 0x8741f00e605b8298126036, 0x4420fd07282e0148093, 0x7e02000f907403941b00b8, 0x8003d01e20e807283401780b70580290140093, 0x4001f20e506c02dc152093, 0x1f9080039416e0a80528280126036, 0xd360460126058010007c032008, 0x6eaf34414007283841700a4050024c10006101f00e0060020, 0x6c881ca0b7049818406c01f, 0x2000f907282dc14009303080d803e018, 0x1b2307c03c81d4078, 0x36479a208003e01ca0bc05b828012606101b00a4040018, 0x364610007283641780b704981e40e40680338184070036, 0x364797608003b01d00e507082f016e0a004982000f20720350160052020, 0x6f5c100079033816408203e01800a4048020, 0x6c8c2000f807403941780b7052828012606101b00a4040018, 0x33210007c03941780b70540280126036]
def ts : List Step := [⟨0x364797608003a01ca0bc05b829014009304001e40e406a02c00d8052020,31,0x2cc02d0113019c039c053812f020604ec041005d016a02e405d00c201dc03e007e005b0216013003780d1017a01340498094020a04a80820100⟩, ⟨0x37ae08003c819c0b204101f00c0052020,5,0x3e027800e8085004c⟩, ⟨0x364610007c03a01ca0bc05b828012606101b00a4040018,62,0x3200aa00b8040c0530131016e026c00d804900aa012c00e80560280022403d808500fa04fc09e80c8015802d4057012c01f8016c0390028017804f802700ee01f004e8026809301380250082812a0208029009381250248048409c8129009801bc06880bd027003280910123024c04a00648100⟩, ⟨0x1b2308003e01ca0bc05b828012606101b00a4040018,21,0xd501ba03a4056812e022c044406600c401b203fc0a080ae0172030807700f801a202f407e804e⟩, ⟨0x364610007e03a01ca0be05d02dc1600ac04981e40e407003080f006c029,40,0x1da03a808c80b20228044c055805a013a0260053806700c2020c026809b00ba024c05a80ba018403b807c009401f8016c082810b021804a8026007500e401bc06880bd014a02a80820100⟩, ⟨0x2f00fc075038412607903a01cc0c2038,8,0x106017c04580a300e401bc06880bd⟩, ⟨0xd9184001f00e505b828012606101b00a4040018,44,0x94019003d8068011003e8041807d0286026c02e8144014a012c03a80aa007401e403d00f401ca03dc0350142009803e004a0128019204b007e005b0214042c086012a020801c809c0100019401bc06880bd⟩, ⟨0x364610007c03941780b7054028012607203080d8050018,30,0x3f007b027402ec05e00290242024c09f00450086011807700f80128049809400c901f8016c082812a0208018809c0100019401bc06880bd⟩, ⟨0x364610007282f016e0a4050024c100079039019c0b0020,33,0xe401cc02cc07800bf00ac047c01d011e019c033c03480c00206017802e80c8016a02e406100ee01f00250096010a021604a8082010000c401bc06880bd⟩, ⟨0xdd583941c20d805e02e01480a004982000c203e01c00c0040018,25,0xd40196009c05e0110021c03380978103015400c401d80b9018401bc06880bd0244048c093012801920400085012a⟩, ⟨0x375619908002f016e0b0052028012608003c819c0bc03e,23,0x254030806b013002ac07800d5014c045c066810f021c02e406100ee01f0042c086812a00c401bc06880bd⟩, ⟨0x1babce8e5d82000f807403941c20c905f02f01700a9050024c100072030816c070031,24,0x40019000e005c015402c408180a6015e02fc09301280192040006b805600aa01bc07c00d1017a049c0928124⟩, ⟨0xd9184001f00e807283841780b705482801260720338184040018,56,0x9e014c029006500d601b804c00e3015603bc07800e90294022403f812700f604940920121005000a405e014900ac05200408084010001f40438147018c032006380ee01f004880918126025003240960129021a04a8082007200c404e008000ca00de034405e80d7⟩, ⟨0x8003a01ca0bc05b828012607203080d803e018,39,0x15805f8135020604840780075013800d4049814b01ae051807700f80128049809400c9025803f002d810502140434095010400e4051401a0062027004dc09b0100019401bc06880bd⟩, ⟨0x3757b2408003941c20bc05b82801260790398184050020,32,0xac02fc09a80f001ae04840558046024801b409280840206049c02f81440148028c05100ee01f00400096010a02160434095007200c401bc06880bd⟩, ⟨0x2000e505e02dc14009303080d803e018,47,0x2580358098012602ac01a80f001aa03700970116006e033004f80c4011003fc06b814c028c02840a680b9018403b807c009401fa04b007e005b02520414086812a020801c809c01000194051409b8136006801bc06880bd⟩, ⟨0xd9269b81740ac054024c0fa07b02b0150058028,12,0x112019003f8042024e01500928044008c031806400c7⟩, ⟨0x36460e505e82e015c0a004981e40e4061,21,0x60024202d007400b5024c04a006480d8010e017404a00f701f00410080006200e401bc06880bd⟩, ⟨0x10007282dc14009303080d803e018,58,0x1e006400f6027c04400e00256036c0a8014f00a201a003380810106020003e805d0142051005280aa007401e403d00f401ca03dc06c006a029c01880a28072027004dc06500ee01f002500930128019204b001a006f01f8016c06880bd02520428085810c0254041009b0100⟩, ⟨0x36479d108003e41ca0dc06c02f016e09303080f0040011,33,0x11b0260030c04d00aa00e200ec01d001d0098011409900a8019401bc07700f801a202f4096010a0254041004e01260250032408000a4024e04940920129⟩, ⟨0x80039416e09303080d803e018,63,0x9402f00230108023000d00060000000c0170020006201c8031013802a4024c0520127024a027000b81240064048400e0027005000a404780d2016c0358068007702a2008405a80ca01f002500910123024c04a0064812c006801bc07e005b01a202f40948105020e0420085010b0254041009b0100⟩, ⟨0x1b7ed9184001f20e505e02dc1500a004982040c2036,19,0x4cc07980be01e203c007f00ab014001d0038806f01dc03e006880bd01fa04100800102⟩, ⟨0x2000f9074039416e0a5050024c10007203080d805201f,40,0xf60060007000d00180254020006b0070024c055803601e2029c079812d026600fc07700f8012804a0064812c01f8016c0828109021a04a80820136020000a80a9806f01a202f4081004e⟩, ⟨0x10007c83a01ca0bc05b828012607203080d805201f,53,0x56007603b005500a001ec025804f00a900d601b801c0093015600d807880a70122024807980f2023e046c08c00cf019a055405c80c201dc03e004a012c006803f002d8105021404340950104020000a80a9806f01a202f40810154009c02840650136⟩, ⟨0x8003e41ca0bc05b828012607203080d805201f,33,0x121002e04d4008004b0140036407f009902ac055002700ee01f0049809400c9025800d007e005b021404a80820136020000a80a9806f01a202f405080ca⟩, ⟨0xdbf6c8c2000f907282f016e0a004982040c2036,17,0xbf01e0037c06b80ab0140055003a007100de03b807c00d1017a04100800102⟩, ⟨0x8c04001f20e505b829414009804980d805001f,23,0x44043812100f603c80968014008a011809980d701b203b807c01260250032408000fc00b6034405e8102⟩, ⟨0x8003e41d00e505e02dc140093039018406c01f,53,0x56007604c405500a001ec0258054806b00dc00e004980ab006c03c40538091012403cc0790094025800d007e005b020a0428086802a00de056005080ca0236033408f80cf02b2055c0168153020c04a80820136020002e4061010201dc03e006880bd⟩, ⟨0x4001f20e505e02dc140093039018406c01f,39,0xac009007b01400050022804601fc038804c815a025a046c066815902ae028405c80c2019403b807c01260250032407e005b020c04a80820136020000b4015015300de034405e8102⟩, ⟨0x4001f20e505b828012607303080d805201f,32,0x25e04cc08d80700260021804180870268003402700ee01f000d003780fc00b6034405e810602a60220045012a0208040000c0125024e02900948136⟩, ⟨0x2000f907282dc140093039818406c01f,25,0x7c002203e40438132008c057009080180248049409380a401f8016c06880bd025204180950104026c04000168153⟩, ⟨0x6eaf5399a206402f41500930308160040019,17,0x26001c0028019004800c001080b5020c04a8015006f01a603e006880bd⟩, ⟨0xf9072836417a0b704981c80c205801b00a403e019,41,0x6c012e019803180500242057801c0093015600d802b80f90128049809400c901f8016c082810d01e801e8039804e008e00ec05500f701f004b0085012a020804d8080002a006801bc06880bd⟩, ⟨0xfc84001f20f107282f416e09303080d805201f,45,0x4800c600e005c00ab01d803c405380de00b4016008c80c1022a047008e80ba018403b80930128019203f002d810d00f401e4039803b015403dc07c012c021404a80820136020000a80a9803400de034405e80fe⟩, ⟨0x4001f20e505e82dc12607203080d805201f,27,0x57c04380f202c003f8050004b01dc040805080ca007602a807b80f8025804280950104026c04000150153006801bc06880bd⟩, ⟨0xd9269b82380a804e024c0fa06101e00a003e019,19,0xbc01100890066009001e8030024e04840928045008c032001a002d005401bc06880bd⟩, ⟨0x11807503a01900bd05b82a412605801b008003e019,27,0x4d0007807b016000440890121002c02d007400db025602d407701260250032401680d801ca03d003d007901f001bc06880bd⟩, ⟨0x10007c839416e0a0049818406c01f,31,0x3840b180f9010e04c80b101610154034c07b806a02b6057407c01260250032401a006f01f8016c06880bd02520418083812a020804d80800153⟩, ⟨0x22008003981780b7054029c140093,11,0x35406e80e9015a02b807700f801a202f40888116⟩, ⟨0x44010007c03981780b70540280126036,14,0x7d80f000b201600b2811a0226031c05d00c201dc03e006880bd⟩, ⟨0x6c8f34410007603a01ca0e105e02dc14009c04982000f207202c00a4040019,16,0x1a002c00a8024027600c0090010602540410080002d005401bc06880bd⟩, ⟨0x6c8f3a20e504982000f207202c00a4040019,21,0x2500bc0028049800d0138005c04a0126025003240828106021604a80820100005401bc06880bd⟩, ⟨0x6c8c2000f807282f016e0a004982000e405801b00a4040019,25,0x167024203100b400d401b4030c0978166009c03b807c00fd01f8016c02e8094027003280820100005401bc06880bd⟩, ⟨0xd9184001f00e505e02dc1500a004982000e405801b008003e019,40,0x200100180009004a0350046802600bc030c090809302cc0050022804301dc03e007e81260250032407e005b020a0418085812a005a017404a013801940410080002a00de034405e8169⟩, ⟨0x2000e505e02dc140093039018406c01f,40,0xac04d405f812101e0027001a8093028e035c0b5010300ba03b807c0094024c04a0064812c006803f002d8105021404340950104005401c803780d1017a00b009c0164026c04000650153⟩, ⟨0x2f008003c81cc0b0038,3,0x17c05180a2⟩, ⟨0x80039416e0a0049818406c01f,21,0xf702d601740b6002c00e404e00b200ca01f00250085812a020804d8080002a02a601bc06880bd⟩, ⟨0x1b7ed9184001f20e506f037017c0bc05c024c102061,17,0xf5018a040407f00aa01560280039807400e201bc07c00d1017a04100800102⟩, ⟨0x8802000f907282dc12607203080d805201f,39,0xe40258093014000d807f00f1008203c802d00580236044c05d00c201dc02500960034020a0424085012a020804d8080002a02a601e007c006f01ac05b406880bd00b6040805080ca⟩, ⟨0x2000f907282dc12607203080d805201f,40,0x14003ac025811900760470055013001b4030c06200cd02de02e406100ee025800d0085012a020804d8080002a02a601d803b806f01f00358047008f02da03f002d80d1017a040805080ca⟩, ⟨0x10007c839416e093039018406c01f,50,0x400090084000000f801e000400c400e00300240048400a004502e005b80508021016a03280770126025003240960034020c0420085012a020804d8080002a02a601e003b806f012002d806900f8011e03f009900d602da034405e805b⟩]
def os : List (Nat × Nat) := [(319,0x364797608003a01ca0bc05b829014009304001e40e406a02c00d8052020), (320,0x37ae08003c819c0b204101f00c0052020), (321,0x364610007c03a01ca0bc05b828012606101b00a4040018), (322,0x1b2308003e01ca0bc05b828012606101b00a4040018), (323,0x364610007e03a01ca0be05d02dc1600ac04981e40e407003080f006c029), (324,0x2f00fc075038412607903a01cc0c2038), (325,0xd9184001f00e505b828012606101b00a4040018), (326,0x364610007c03941780b7054028012607203080d8050018), (327,0x364610007282f016e0a4050024c100079039019c0b0020), (328,0xdd583941c20d805e02e01480a004982000c203e01c00c0040018), (329,0x375619908002f016e0b0052028012608003c819c0bc03e), (330,0x1babce8e5d82000f807403941c20c905f02f01700a9050024c100072030816c070031), (331,0xd9184001f00e807283841780b705482801260720338184040018), (332,0x8003a01ca0bc05b828012607203080d803e018), (333,0x3757b2408003941c20bc05b82801260790398184050020), (334,0x2000e505e02dc14009303080d803e018), (335,0xd9269b81740ac054024c0fa07b02b0150058028), (336,0x36460e505e82e015c0a004981e40e4061), (337,0x10007282dc14009303080d803e018), (338,0x36479d108003e41ca0dc06c02f016e09303080f0040011), (339,0x80039416e09303080d803e018), (340,0x1b7ed9184001f20e505e02dc1500a004982040c2036), (341,0x2000f9074039416e0a5050024c10007203080d805201f), (342,0x10007c83a01ca0bc05b828012607203080d805201f), (343,0x8003e41ca0bc05b828012607203080d805201f), (344,0xdbf6c8c2000f907282f016e0a004982040c2036), (345,0x8c04001f20e505b829414009804980d805001f), (346,0x8003e41d00e505e02dc140093039018406c01f), (347,0x4001f20e505e02dc140093039018406c01f), (348,0x4001f20e505b828012607303080d805201f), (349,0x2000f907282dc140093039818406c01f), (350,0x6eaf5399a206402f41500930308160040019), (351,0xf9072836417a0b704981c80c205801b00a403e019), (352,0xfc84001f20f107282f416e09303080d805201f), (353,0x4001f20e505e82dc12607203080d805201f), (354,0xd9269b82380a804e024c0fa06101e00a003e019), (355,0x11807503a01900bd05b82a412605801b008003e019), (356,0x10007c839416e0a0049818406c01f), (357,0x22008003981780b7054029c140093), (358,0x44010007c03981780b70540280126036), (359,0x6c8f34410007603a01ca0e105e02dc14009c04982000f207202c00a4040019), (360,0x6c8f3a20e504982000f207202c00a4040019), (361,0x6c8c2000f807282f016e0a004982000e405801b00a4040019), (362,0xd9184001f00e505e02dc1500a004982000e405801b008003e019), (363,0x2000e505e02dc140093039018406c01f), (364,0x2f008003c81cc0b0038), (365,0x80039416e0a0049818406c01f), (366,0x1b7ed9184001f20e506f037017c0bc05c024c102061), (367,0x8802000f907282dc12607203080d805201f), (368,0x2000f907282dc12607203080d805201f), (369,0x10007c839416e093039018406c01f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 319 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x2a315009dc4ec26f136899a4c926393009784b2247921090247521610ac81a4051fa0fa47963c91da0db86d435c19c0cdc65c2ff17d8be05e42d216889d046221e10e886c42e212106882c3fc1fc0fd07943961ae0d186602b61580ab85241580aa046022c00a003 else 0x46c20d90588154099f18f827be3de9eecf607ac3d59ea8f527a83cd1d44ea074f3a71d24e8c73d39e1ca4e4c7253911c1ce0870137f1be0dd66e73599a98d466a234e99b4cb663c316985cc005ee2f01770bae5ca2e11700b7e5be2d996c8b605aa2ce15d4ae456d) else (if page<3 then 0x660b30196ecb165832b9958c9b64a31fd7c6bdd5ee2f5d75ab885c2aca5588ab05512a7951aa8053aa9c94d8a5a52c295d4a4a4051f28ed46ca2d507282d4129f84fa27cd3de9dc4d926a534a9a44d1a6852c09574a9a51927e93c49924ad252927492a47d2168f0 else (if page<4 then 0x806402e012ff67e1bd91ec2f0c7773ba9dd2eda7683b31d8cebe75cbaddd2ee92748ba19cf2e707343995cbae5c7253915c7ce32712b829c0ee0470037c9be2ded6f23731b6cd916c3b611abcd3d673338d9c4ce1670335d9accd566a334d99eccd666332d994cc3 else 0x4b5e5ad2d596a4b4e5a52cc965cafe55f2a8951ca6a53127d931c9824bf257927c91247322d91648aa45122190fc872437219904c7fa3fb1fb8fcc7ce3df1ed8cb464e3171898c3c5ea2eb1648ad455e26512b88f42d6137088840c1d2051027809404601d00d))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 43, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4677 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 299) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg299 : ∀ k : Fin 5, 4677 ≤ seedRef (299+k.val) ∧ seedRef (299+k.val) < 4730 ∧ seedMask (299+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (299+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 299 ≤ i) (hi : i < 304) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg299 ⟨i-299,by omega⟩
  rw [show 299+(i-299)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg304 : ∀ k : Fin 5, 4730 ≤ seedRef (304+k.val) ∧ seedRef (304+k.val) < 4781 ∧ seedMask (304+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (304+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 304 ≤ i) (hi : i < 309) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg304 ⟨i-304,by omega⟩
  rw [show 304+(i-304)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg309 : ∀ k : Fin 10, 4781 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 4824 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (309+k.val)-4781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 319) : 4781 ≤ seedRef (i) ∧ seedRef (i) < 4824 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-4781) := by
  have h := origin3Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4781 ≤ i) (hi : i < 4824) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-4781) := by
  simpa only [show 4781+(i-4781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-4781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4824, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs304 : i < 304
  · by_cases hs299 : i < 299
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
  · by_cases hs309 : i < 309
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4]
  by_cases h : i<4824
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4824 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4824) hj
    change Sat f (wantedMask (i-4824))
    rw [q]
    exact outGood f good _ hj
