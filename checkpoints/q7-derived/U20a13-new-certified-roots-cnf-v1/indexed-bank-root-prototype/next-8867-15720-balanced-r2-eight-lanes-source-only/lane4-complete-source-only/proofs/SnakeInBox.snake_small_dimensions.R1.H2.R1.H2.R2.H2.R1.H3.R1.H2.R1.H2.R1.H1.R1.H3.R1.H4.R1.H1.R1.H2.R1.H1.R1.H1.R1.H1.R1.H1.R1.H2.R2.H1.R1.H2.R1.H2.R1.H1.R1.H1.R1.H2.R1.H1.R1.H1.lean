import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x6d4b5920e607201a00b40580280124010005, 0x34012005, 0x2480a4012005, 0x22005002080a4022005, 0x26005, 0x26409a01d007803801a80a4028005, 0xd402a005, 0x1a80a404a005, 0x37ae04d02480d4052005, 0x10e831814c096047022010e006, 0x9401a00700300148098048008, 0xdeb81840b603c010007c02800c, 0xcbb0240114010, 0xcbb0248120010, 0x308144092011, 0x3881840a2011, 0x13201d00d8066012, 0xcbb6524124012, 0x9a02d007803801a80c8048014, 0x47817e08f02f008003e01a, 0xba01b, 0x33700eb06f03701b60a004c824410e01e, 0xcf02f814009f04d025811c01e, 0xcf037817c0a004f826812c01e, 0x66e013c01e, 0x6c8b58e16007002000c205a02c014004001f, 0xd6485801c008002c014004001f, 0xd6485801c008003c814004001f, 0x2080fc07601f, 0x3f810407e01f, 0xb003800fe06102c014008201f, 0x6b241fc0fc070016008201f, 0x6eac1fc07a03b018408201f, 0x3f81840be01f, 0x93813e01f, 0xa0020008203e01a80c0052020, 0xa0020008203e01e00e0060020, 0x35920f807002000f206802c0140070020, 0xb0038010006102e01600a0020, 0xd7b6b1c2c00e006b035010007f03081600a0020, 0xdd583f01c008003081600a0020, 0xb0038010006102f01700b0020, 0x184082021, 0x1b2307582000f206802c00e006a027, 0x1dc0ce027, 0x388104062029, 0x1a140758104062029, 0x2080e406a029, 0x3c8104072029, 0x348194092029, 0x34819c092029, 0x1b2307581e40d2029, 0xf807803ac0d2029, 0x5882a414a029, 0x7482a414a029, 0x7482c4152029, 0x960152029, 0x608204082031, 0x1ec076033, 0x166033, 0xda03d01780b805a8290128034, 0x34dc0ba05a02b8158034, 0xcf383ac168034, 0x10407a035, 0x5e00fa0790340160082035, 0x3c81d40aa035, 0x3c81d40ca035, 0x3e81e40ea035, 0x99016a035, 0xdb02f81700b7059029812c036, 0xdb03d817c0b805b829812c036, 0x34dc0c105f82b013e036, 0x99816e037, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0xd37690417403a, 0x15509380fa03d, 0x17e03f, 0x4e2040, 0xb001e40c205e02c013c09a041, 0x4081c40c2041, 0xdbd83f81f00f204081c80c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x1f00f00758380102041, 0x6082fc162041, 0x808304162041, 0x80830417e041, 0xd4e69b4190048, 0xd6569bc190048, 0x30814409a049, 0x3881840a2049, 0x1e00eb04801840a2049, 0x3591a9b0e603b01b80ca06201840a2049, 0x192049, 0x3b01b80d006683281820a9050024812204c, 0xd646a6c19804c, 0xd656a7419804c, 0x1840ba04d, 0xd656a7419c04e, 0x5801c008003081780b0050, 0xd646a6f2ec19006082a414009204381c40c2051, 0x69bf2900eb04881c40c2051, 0x1e00eb0700338190051, 0x1a2051, 0x1b22d6381680ac054, 0xd6481680ac054, 0x1ac906b03500ac054, 0x3c81dc0ce057, 0x1ae057, 0x1b2059, 0x35edac706c832413205b, 0x1b605b, 0x1f40c205d, 0x1ba05d, 0x1be05f, 0x21103901a80cc064, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1d2069, 0x1d606b, 0x1b230c884001f00eb0680320122070, 0xdbe07c01d60d006482c0152070, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0xdbf6d441e0070, 0x1b7d07c03c80f0072, 0x1d6073, 0x1ea075, 0x1ee077, 0xd9183e01d6078, 0x1b7dd9183e01e4078, 0x6b241f0078, 0x1bab07c03c41d60d006082d016007c, 0xdd587f02000f907582f016a07c, 0xfe03f41f40f4076037017807c, 0x6eaf5921fc08003ac1ac07c, 0x6eac3f810007d03b01b607c, 0x7f02000fd07d03b01b807c, 0x6eac3f810007d03b01b807c, 0x3f810007e83d01d607c, 0x6eac1f807c, 0xab01fa07d, 0x6eac2000eb06f03041780b805b82c014007e, 0xdd587f82000f907582f816e07e, 0x6eac1fc07e, 0x202081, 0x548264112087, 0x4f824411e087, 0xf107583a01a00b80580264122087, 0x7883ac1d00c90580264122087, 0x126087, 0x5b826412e087, 0x5b82a414e087, 0x39c0eb06f034019e087, 0x6401a00b00500244118088, 0xb8058028013609904b024411c088, 0x6401a00cd0580280122088, 0xcc03041520a004c8258128088, 0x3300c105a826412c088, 0xd403a01700b00548298148088, 0x1d608b, 0x4420dc06d02f01740a004f025012408c, 0x9903980eb06e034019a08c, 0x33412208d, 0x12a08d, 0x6082c4152091, 0x78834419a091, 0x4420f206d03581a8092, 0x4600f206d03581a8092, 0x2d4132095, 0x136095, 0x1ba095, 0x13306d817c0b805b82c814c096, 0x13306d81ec0b805b82c814c096, 0x304142099, 0x6082e4152099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x1ac907c83681b2099, 0x8841f40de06e036c19409a, 0x8c01f40de06e036c19409a, 0x36c13e09b, 0x1c008003041780b805b82c014009f, 0x6082fc16e09f, 0x6f836c19e09f, 0x7f837c1b609f, 0xe004001820be05e02e01600a0, 0x1a407202d01580a5, 0x7883041620a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x3e00f107583a01a00b0, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0xd902e81680b3, 0x30417a0b5, 0x7f830417e0b7, 0x1d60bb, 0x8083f41e20c1, 0x8083fc1e20c1, 0x8083fc1fa0c1, 0x3641aa0c5, 0x3641ae0c7, 0x7601f00e006c83581a80c8, 0x7a01f00f007483981c80c8, 0x1d60cb, 0x3741b60cd, 0xd6483681ac0d4, 0x3e80fc07c03d41c80d4, 0x3741b20d5, 0x3d41b20d5, 0x1b60d5, 0x3ec0fe07c03dc1cc0d6, 0x37c1b20d7, 0x3dc1b20d7, 0x7c83d41d20d9, 0x7c83dc1d20d9, 0x8083e41d20d9, 0x7c83dc1ea0d9, 0x8083e41ee0d9, 0x3f41ba0db, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x6df36460eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x37ae11f, 0x37ae129, 0x420133, 0x37ae135, 0x37ae141, 0x37ae161, 0x37ae179, 0x440191, 0x452191, 0x45a191, 0x438199, 0x440199, 0x450199, 0x45a199, 0x462199, 0x43a19f, 0x45a19f, 0x4421a5, 0x4521a9, 0x4421b3, 0x4421b5, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4501b7, 0x4581b7, 0x4621b7, 0x4581c1, 0x4381cd, 0x4421cd, 0x43a1cf, 0x4601d9, 0x4521e9, 0x4401f1, 0x4521f1, 0x4421f5, 0x43a1f7, 0x4401f7, 0x4501f7, 0x4421fd, 0x4481ff, 0x4b224f, 0x9c04c8259, 0x4ce259, 0x55a259, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3645af7, 0x36f5b4f, 0x1acb, 0x36a60f2, 0x6b241c008002c01580a0020, 0x6f5c0ea068030810406c03501980a4022005, 0x37562660a003ac1d20e006c83241820b705902c015209e04c821c08203c01c00c004001f]
def ts : List Step := [⟨0x37afac907581e40ea068030816008203501800a403e005,23,0x34036800300de01e4006004c0088010c016805401ea03e807380e8025a03ac0160041001000c40048129⟩, ⟨0xdebeeac1d60e907003641820b705902a413208703a818409004101a80c005201f,37,0x93003e013c013011c00a4042c03f00b1018c038c0710086026203bc094812700b604c007c00eb01dc03c4000011f005802cc04d809c00e201e801c80410062009008e803a⟩, ⟨0x1babd6485801d60e907003041680b005482000ea07002c00d404001f,9,0x45010e0220063006b00fc007009480f1⟩, ⟨0x6f5f7560eb07483801b20c105b82d015209904381d40c204802080d405201f,44,0xde01e0036004c0088010c0390081025401fc040007e0188031402d8127026600bc01d813201f203e807380e801d603c004100f10250049809200ee005801c403d0039007a005002080310010002400000f7⟩, ⟨0x337026606082e016e0b2058029813208a044021c03c010,12,0x208043400c00b0013e02f804b800e00340484059009b⟩, ⟨0x37afbab07583a41c00d906082dc1680a904c821c0ea061024010406a029,45,0x6f00f201b802600440086015c0438129016a02d006200c5024e017009280ed024404d409a00fa0148039c074012d01d60258059809c00e200e401e812f002801040188008001203dc03d004a023e00e8000012c⟩, ⟨0xdeb83ac0f207503401840b004101c00d806a033018009c03e012,15,0x3d80090077003c00b8013004c0088015007c00fa00f602080160041⟩, ⟨0x36e0f807583a419a0c80580280122088,10,0x5500d6013c045007e810c021a039c07400a7⟩, ⟨0xdeb83e01d60e906403041700b7058029814009604401d40c2058026010406c03501980c005202400f8048020008,29,0x53004a0338027804702700038090812201da04940318127010e04dc00600f501f002900758082025603c009200ee005801e8018803d⟩, ⟨0x1bd7dd583e01d60e907003201820b805b82d01520a60500258110075030816009804101a80cc05202400f8048020008,32,0x44021006700b1008e04e000701210078048802680ed024a018c0938123026600c0017803b027203e406780a4024803b8016004a023e00e801c803d⟩, ⟨0x6eac4cc16007c83ac1d20e006c830416e0b2054829813209604902200c2041,28,0xec02ec01580af015c015403a00a101180404055811b021c043408500b101c6038805b80b801d603a407600d7005802c80598071⟩, ⟨0x6f5f75626407583a41c00d906082dc152099043818406a029,51,0x1f8044005e00d6009c0210054010e04a4093812501da048809a813a027600100050061026c04bc01e8014000e011800480310010010407b80f901f40290078809a000c00000160050023c02c804b00b301360270025011f007401c403d0039⟩, ⟨0x37afa9dcbb03e01d60e907003041700b7058029814009604401840b004902080d805201f,26,0x2d007c0090028009c0064001c017402f001000d6021000e804c0064015004380f901f40290016007a00c204a4093812c⟩, ⟨0xdeb83ac1d20e006c830416e0b40548298132096044018409204101a00a403e005,31,0x802f007300fc02e4063013d025204840938122024a010001f80c70190033c07380e801e204b407580b20166012808f803a00e201e801c8004⟩, ⟨0xdebeeac1d60e907003641820b70548298132096044018409204101a00a403e005,35,0x8003580920194037c06800d501ac036807080dc007c044c08b0114022e0420081010001fe033405100ad027c03e407380e801d203a805900b300e200e401c0061⟩, ⟨0x1a9dcbb05e01f00eb074838017c0b805b82c014c0a004b02200c2058024810406c029,18,0x9c0064001c012002e80100108009c026003200a8021c052002c00f40184093812c⟩, ⟨0x1bd7dd583ac1d20e006c830416e0b4054829813209604902200c204902080d005201e,26,0x83810a0198012009d80e2028002f800d012102440494020003f01f203e806380c8019e02c8059804a023e00e80388039⟩, ⟨0xdebeeac1d60e907003641820b7054826410e0610248104068029,50,0x14006b00ac01d40650092011c034006f809101ac035406d00e101b800f808981160228045c084011b0204040007f80cd014402b40a0813f00c203e407380e801d203a8076009a0000048001d002c01640258059809b013801c401c8038⟩, ⟨0xb003ac1d20e005a02a410e061024010406801f,28,0x1c01a4008801d002601f802b80870252048406200c5024e048802e0125008000fc06380c8019e0290078809a000c0000016012c⟩, ⟨0x7c03d016007e83e01d60e907003201820b0030812008201f,15,0x1ac00e80540194021c068012701ac016c07380e801d203a8077002c⟩, ⟨0xdd58ab02c00eb07483801b20c105b82c01520a404c821c0c204802080d806801f,38,0x6f004801a4016804600ac016a051004880da01c2037001f01160228046008481170210046c081010001fc03fc06680a2015a050c07380e801d603a4076009a012c02cc04d809c⟩, ⟨0x7a03800fd07c03ac1d20c806082f01700b7058028009001e,10,0xd00bd0244034007680d600b8039c074012c⟩, ⟨0x1bab15603ac1d20d906082e016e0b5058029814809904b024811004802080d806801e,34,0x6f004801a4016804600ac016a051804880da01c2037001f010f0228046008481170210046c0810101020003f807f80cd014402b407380e801d603a407600b2⟩, ⟨0x37afbab13203ac1d20e006c830416e0a904c821c0c2029,48,0x1c01a40088027006401f80098057010e04a409080c4018a049c091005c024a010001f8147028a050809e0038007201e807c80c70190033c05200f10134001800001200058014008f00960166026c04e004a023e00e8038812c⟩, ⟨0x35922ac0cc85e01f00eb07003041700b705302580c205802080d805201f,19,0x23c0488021019c016802400830108012c0260035006401500438129023603fc08480fe⟩, ⟨0x37561fc0b003ac1c00db06082fc16e080030816008201f,10,0x15802300e8025004600ce00b403a4076002c⟩, ⟨0x37afbab0fe07d83801b607c03ac1c00db06b03041780b805b82c014c0a004b01e40c205802080d805201f,13,0x3601a2013006f0084018201200a5003200a803e407d00e8⟩, ⟨0xdbe6b204520eb06483041600a9050021c0c2051,13,0x7d00d001ac09200ee013403f008b0121024403b40928127⟩, ⟨0x1bd7dd583e01d60e8070036c1ac0c906082dc16a0b0054826410e06102c010405201f,46,0x4c8057001c006c002814c010a02040a580f301f202900758082024c04900770000005802c80668100023603fc084811801fc043c0808121024403b409281270292028804b004a023e027004d80b3024000e807d0073⟩, ⟨0x6f5f7560f807583a01c00d906082dc16a0a904c821c0c204802080d005201f,37,0xda012200f8046003700b2053405600b50168016c093814901f4039c07580e901d803b804d012001660270025011f007401c405680cd0204046c084011701fe028804d8096⟩, ⟨0x3801b607c83641820be05e02e016e0b0053028012c036,3,0x3940608048⟩, ⟨0x1bab0fe05801d60e006d830417e0b7030816008201f,4,0xac02500a500ce⟩, ⟨0x37afbab07583a01c00d906082dc16a0a904c821c0c204802080d005201f,33,0x3e006e03900a7804802a002b005b80b8029c043c08481080236040808080fe01fe033405100ad01f203ac04d00b2012c02cc04d809c0094047c01d0071⟩, ⟨0x37562210b003d81d60e8070036c1820b805b82d01600a9053025811006102c010406c01f,10,0x83010c014601200610150020a046c06380e7⟩, ⟨0x6eaf6479760b003d81d60e8070036c1820b805b82d01600a9053028012c09204602200c2058028810406c01f,10,0x8807e001e032404f011501f60548078806b⟩, ⟨0x1bd7dd583ac1d00e006c830416e0a904c821c0c204802080d005201f,48,0x2201f800780c30152054c05400840142013000e803200a800d40a480d9010e04a409080b6016a02d0093812200b80494020003f02a203e407d00c70190033c078809a024000b005900960166026c04e004a023e00e8038812c⟩, ⟨0xdd58ab033216007c03ac1c00d606a03241820b0054828010e08003c01840b0020,24,0x1a402340730091012800a8014812a0298021c042808101d203b00410126024803b8080011b0156026807f80eb⟩, ⟨0x43a0f8073036c1ac0c105c02dc14c0a004f825806c01e,9,0xde0180012000c80bc017c040c0848118⟩, ⟨0x37afbabd6486641f00eb07403801ac0d4064830416e0b0054826410e0800308160082029,39,0x98027002f011601f802d004f019201200358084004e013001a803202aa03e007c80fa01e203c80760120023a00b005900b301360270025011f0074046c07f810901fc04580800129⟩, ⟨0x1bd7dd5eb243320f807583a01c00d606a03241820b705802a41320870308160082029,3,0x1500438157⟩, ⟨0x6f5f75619907c03ac1d00e006c83241820b705802a4132087030810405201e,23,0x560093812501da048800d0156015602d405a00e801d6026805900b301360270025011f007401c407f80fe⟩, ⟨0x6f5f75619907c03ac1d00e006c830416e0b0054826410e061024010405201e,28,0x108012002600be0064015001a801a010e04a4091012701da016c02e015901f403b8059809b0138012808f803a00e2042407f012c⟩, ⟨0x37afbab07583a01c00d906082dc16a0b0054826410e061024010405201e,24,0x2440068076804900b8053c05b015a018e02c8059809c0094047c01d00cd021203f808781010144026c04b012c⟩, ⟨0x1bd7dd583ac1d00e006c830416e0b5054826410e0610240104068029,36,0x122023006d00ab01c80370070003e009000dc02c005902b6042408b8108023603f807f80cd014402b407380eb01d203b004d0120012c02cc04d809c0094047c01d0154⟩, ⟨0x6f5f75626407583801b20c105b82a41320870308120068029,61,0x6600a2019005f8076014c02e808500a8015e0120050808400d6044007f004c004e02f00ab003200a800d405f00d9010e04a400d00b6016a02d0093812200b80494020003f02b8055007c80fa018e032006780e801d8035c0160050023c02c804b00b301360270025011f007401c40a4012c⟩, ⟨0x37afbab10e83e01d60e006c835c1820bc05c02dc1600a60500258110087030810406c01f,24,0x2c0054015802300a60248067005a0090002c07000d401be03d007c80eb010404ac0780001000000b00388109⟩, ⟨0x1bd7dd5eb2044221d0ec07001f00eb07003641820bc05c02dc1600a6050027812c094044021c0c204902080d805201f,37,0x28012a01940608063019c029c04a000e0040001403000a501a6036c06e80d502bc03cc07c80cf014803a406b812401dc0268000002c00e201840888121024403b40928127⟩, ⟨0x1bd7dd583e01d60e006c830416e0b5054826410e061024810405201f,37,0x5001e017c06180a902be048409100ed024a049c0a4802401e603e804d00000240047405900b30138012808f803a00e202b406680ff01fc043c08081130204028804d8096⟩, ⟨0x7c036c0f807583a01c00d906b83041700b7058029812c061024810406c01e,26,0x2f007e025c04a4093812501da048800d0053019602f8067005a0090038003800eb01d203a804100f1025603c00160071⟩, ⟨0xab03f80fd07a03ac1b80bc,4,0x114024407480ec⟩, ⟨0x19907583a01b80c405801840a2049,15,0x4a403f00c900c0017803580e901ae03c409200ee022203fc08b0100⟩, ⟨0x1bab15606642c00f807583a01c00d906082f01700b7058029812c061024810406c01e,22,0x14005502c601d0048016201a6037006d80d502c200b00388061023603fc08480fe022c04000898102⟩, ⟨0x37afbab07c03ac1d00e006c830416e0b5054826410e0610248104068029,28,0x1aa0370070003e009000dc02c016402c0044c0848108020403f807f80cd014402b407c8120012c02cc04d809c0094047c01d0061⟩, ⟨0x1bd7dd583e01d60e807003641820b7054826410e0610248104068029,28,0x13002a403f000f00bc004003580270064015001a8087025204840938122024a010001f8165018e032006780f1013400b00598071⟩, ⟨0x1bab0fe07c039c1c00db05801f20eb07403801b20c806082e016e0b505802981400960438184082036,17,0x9d00d401ac03b00280056015403a0089019601680a780e901d400b003880cd⟩, ⟨0x37562ac0b003e41d60e807003641820b705a82a41320870308124082036,28,0x54024402a805f0112030c054805902ce043c08b01120212046c080810001fc03fc06680a2005802c804b00b3013602700388061⟩, ⟨0x19907583a01700b405802a414c088,8,0x14603080830105020003fc06380e7⟩, ⟨0x6a772ec0eb06e03041520a004901840a2049,9,0x6200c8003c02e801000d603a406b812c⟩, ⟨0xd64e6e02c00eb07003701b60a004c824410e08003081600a0020,4,0x2e01d8033801c⟩, ⟨0x1b2307581a4092029,7,0x1e4019803401ce03a009680eb⟩, ⟨0x37afbab13203ac1c00d906082dc1520990438184068029,39,0x360032016a00ba00080b60073017204a4090812702440494020003f02d00598002015d01f2031c06400cf01ce03a009680eb013400000900050023c02c8025011f007401c40a4012c⟩, ⟨0x3320eb07403041700b705a02c81520a604b0220082036,5,0x4700b004240b480fe⟩, ⟨0x3757a6e13306d82800eb06082e016e0a604b02000c204101a80cc05201f,15,0x48c02680300078009401100ce009e021002380b1019e00b0025003d⟩, ⟨0x1b707583a01700b405802a414c088,8,0x146030808301050218042806380e7⟩, ⟨0x9981f00eb07403641820b805b82d01640b0054829812c088,16,0x146030808301050234046406f00ce01c0011c0588170018e039c074004a⟩, ⟨0x1bd7dd583e01d60e806e03641820b805b82d01520a604b02200ea06102080d4052005,32,0x24a049c076808702440114090808e001c046c097810a006c02c00618058015201640b880a401d203b0025011f007400f400a00090062010400400f7⟩]
def os : List (Nat × Nat) := [(305,0x37afac907581e40ea068030816008203501800a403e005), (306,0xdebeeac1d60e907003641820b705902a413208703a818409004101a80c005201f), (307,0x1babd6485801d60e907003041680b005482000ea07002c00d404001f), (308,0x6f5f7560eb07483801b20c105b82d015209904381d40c204802080d405201f), (309,0x337026606082e016e0b2058029813208a044021c03c010), (310,0x37afbab07583a41c00d906082dc1680a904c821c0ea061024010406a029), (311,0xdeb83ac0f207503401840b004101c00d806a033018009c03e012), (312,0x36e0f807583a419a0c80580280122088), (313,0xdeb83e01d60e906403041700b7058029814009604401d40c2058026010406c03501980c005202400f8048020008), (314,0x1bd7dd583e01d60e907003201820b805b82d01520a60500258110075030816009804101a80cc05202400f8048020008), (315,0x6eac4cc16007c83ac1d20e006c830416e0b2054829813209604902200c2041), (316,0x6f5f75626407583a41c00d906082dc152099043818406a029), (317,0x37afa9dcbb03e01d60e907003041700b7058029814009604401840b004902080d805201f), (318,0xdeb83ac1d20e006c830416e0b40548298132096044018409204101a00a403e005), (319,0xdebeeac1d60e907003641820b70548298132096044018409204101a00a403e005), (320,0x1a9dcbb05e01f00eb074838017c0b805b82c014c0a004b02200c2058024810406c029), (321,0x1bd7dd583ac1d20e006c830416e0b4054829813209604902200c204902080d005201e), (322,0xdebeeac1d60e907003641820b7054826410e0610248104068029), (323,0xb003ac1d20e005a02a410e061024010406801f), (324,0x7c03d016007e83e01d60e907003201820b0030812008201f), (325,0xdd58ab02c00eb07483801b20c105b82c01520a404c821c0c204802080d806801f), (326,0x7a03800fd07c03ac1d20c806082f01700b7058028009001e), (327,0x1bab15603ac1d20d906082e016e0b5058029814809904b024811004802080d806801e), (328,0x37afbab13203ac1d20e006c830416e0a904c821c0c2029), (329,0x35922ac0cc85e01f00eb07003041700b705302580c205802080d805201f), (330,0x37561fc0b003ac1c00db06082fc16e080030816008201f), (331,0x37afbab0fe07d83801b607c03ac1c00db06b03041780b805b82c014c0a004b01e40c205802080d805201f), (332,0xdbe6b204520eb06483041600a9050021c0c2051), (333,0x1bd7dd583e01d60e8070036c1ac0c906082dc16a0b0054826410e06102c010405201f), (334,0x6f5f7560f807583a01c00d906082dc16a0a904c821c0c204802080d005201f), (335,0x3801b607c83641820be05e02e016e0b0053028012c036), (336,0x1bab0fe05801d60e006d830417e0b7030816008201f), (337,0x37afbab07583a01c00d906082dc16a0a904c821c0c204802080d005201f), (338,0x37562210b003d81d60e8070036c1820b805b82d01600a9053025811006102c010406c01f), (339,0x6eaf6479760b003d81d60e8070036c1820b805b82d01600a9053028012c09204602200c2058028810406c01f), (340,0x1bd7dd583ac1d00e006c830416e0a904c821c0c204802080d005201f), (341,0xdd58ab033216007c03ac1c00d606a03241820b0054828010e08003c01840b0020), (342,0x43a0f8073036c1ac0c105c02dc14c0a004f825806c01e), (343,0x37afbabd6486641f00eb07403801ac0d4064830416e0b0054826410e0800308160082029), (344,0x1bd7dd5eb243320f807583a01c00d606a03241820b705802a41320870308160082029), (345,0x6f5f75619907c03ac1d00e006c83241820b705802a4132087030810405201e), (346,0x6f5f75619907c03ac1d00e006c830416e0b0054826410e061024010405201e), (347,0x37afbab07583a01c00d906082dc16a0b0054826410e061024010405201e), (348,0x1bd7dd583ac1d00e006c830416e0b5054826410e0610240104068029), (349,0x6f5f75626407583801b20c105b82a41320870308120068029), (350,0x37afbab10e83e01d60e006c835c1820bc05c02dc1600a60500258110087030810406c01f), (351,0x1bd7dd5eb2044221d0ec07001f00eb07003641820bc05c02dc1600a6050027812c094044021c0c204902080d805201f), (352,0x1bd7dd583e01d60e006c830416e0b5054826410e061024810405201f), (353,0x7c036c0f807583a01c00d906b83041700b7058029812c061024810406c01e), (354,0xab03f80fd07a03ac1b80bc), (355,0x19907583a01b80c405801840a2049), (356,0x1bab15606642c00f807583a01c00d906082f01700b7058029812c061024810406c01e), (357,0x37afbab07c03ac1d00e006c830416e0b5054826410e0610248104068029), (358,0x1bd7dd583e01d60e807003641820b7054826410e0610248104068029), (359,0x1bab0fe07c039c1c00db05801f20eb07403801b20c806082e016e0b505802981400960438184082036), (360,0x37562ac0b003e41d60e807003641820b705a82a41320870308124082036), (361,0x19907583a01700b405802a414c088), (362,0x6a772ec0eb06e03041520a004901840a2049), (363,0xd64e6e02c00eb07003701b60a004c824410e08003081600a0020), (364,0x1b2307581a4092029), (365,0x37afbab13203ac1c00d906082dc1520990438184068029), (366,0x3320eb07403041700b705a02c81520a604b0220082036), (367,0x3757a6e13306d82800eb06082e016e0a604b02000c204101a80cc05201f), (368,0x1b707583a01700b405802a414c088), (369,0x9981f00eb07403641820b805b82d01640b0054829812c088), (370,0x1bd7dd583e01d60e806e03641820b805b82d01520a604b02200ea06102080d4052005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 305 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x37a1bb4dae6d535c1850c2460d3059808c005f22f89798bb65d52ea15f8aea50727b13b89da4e926292c094a4a424a121c90c48323e91e48c646123011608a844b22190b881634c1980c8c62e30e1778bb84a41c30a683e41d20bf05c82cc15e07a03701a4056028 else 0x5a4ad21686b4158f2c0159aacc564294d484a34514a89d4249fa4fb27413949c94e2270d3629b04cea6252be94a4a4a4cd1ee8de46ea3711ac8d2468a22110488143b21890c286042fa1790b0856412a010f907a03cf9e40ec075b3ab9d30e707333959c88e3a6f8) else (if page<3 then 0x757ba9dd3ce8874139f9ce2e6f736b9a5ccee6672ab945c46e2170d3835c14de16eeb729b72d496a434f1a56d22665b315972cb7657b2b594cc9263d31bd8cec65629b10d81cbf35f2af897babc75e2af0177ebbc5ddaebd74cba15be2ded6f4b765b8ad8d6b0b4a else (if page<4 then 0x92e496e4a7252928489e3f71ba8d0465e31b17a8b3453626513089744b2255127893449624911688743721ad0d4869c34a1a30c3860c2fe16b0b485942c215908583b414a0a304a819c06a02f0167f2bee9f48f8f7bc3dddee6f6c7aabcede6af3478ebb89d70eb6 else 0x1467a3350d28514279b54d9a6c73619afcd7a6bb35b9abcd3a6993319974cb264b3179884c025fd2fd97c4bd25e52e29694b065792bb950ca4251f28e946ca3251728694049da4d1265930c9824bf25e))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4977 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4977 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4977 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4977 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 44, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4977 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 300) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4977 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4977) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg300 : ∀ k : Fin 5, 5116 ≤ seedRef (300+k.val) ∧ seedRef (300+k.val) < 5224 ∧ seedMask (300+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (300+k.val)-5116) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 300 ≤ i) (hi : i < 305) : 5116 ≤ seedRef (i) ∧ seedRef (i) < 5224 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5116) := by
  have h := origin4Pg300 ⟨i-300,by omega⟩
  rw [show 300+(i-300)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5116 ≤ i) (hi : i < 5224) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-5116) := by
  simpa only [show 5116+(i-5116)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-5116) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5224, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs300 : i < 300
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin4Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 66 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 2, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<66) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<66) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State5]
  by_cases h : i<5224
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5224 < 66 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5224) hj
    change Sat f (wantedMask (i-5224))
    rw [q]
    exact outGood f good _ hj
