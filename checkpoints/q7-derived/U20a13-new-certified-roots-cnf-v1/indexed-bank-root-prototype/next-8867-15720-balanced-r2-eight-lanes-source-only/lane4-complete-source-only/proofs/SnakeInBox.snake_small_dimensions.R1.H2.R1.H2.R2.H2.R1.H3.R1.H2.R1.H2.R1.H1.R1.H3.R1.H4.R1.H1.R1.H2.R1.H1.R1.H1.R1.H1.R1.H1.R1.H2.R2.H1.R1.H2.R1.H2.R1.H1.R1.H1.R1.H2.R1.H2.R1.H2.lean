import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x148044012005, 0x2480a4012005, 0x13401a005, 0x22005002080a4022005, 0x26409a01d007803801a80a4028005, 0xd402a005, 0x6f5c0b804501e0080034005, 0x1a80a404a005, 0x11404a005, 0x37ae04d02480d4052005, 0xa401a00b00500268124052005, 0x26812408a005, 0x3591a6d066032008a005, 0x37ae07d03c8154092005, 0x112831814c096047022010e006, 0x9401a00700300148098048008, 0x5200b00500248118088008, 0x5200d00610248118088008, 0x5200ce0580280124088008, 0x5200d00580280124088008, 0xa603300b8050026812808800c, 0xcbb0240114010, 0xcbb0248120010, 0x308144092011, 0x3881840a2011, 0x9a02d007803801a80c8048014, 0x66e03300d805c028010e015, 0x19b806c034017c0a0048821c03c018, 0x132019, 0x17c0b601b, 0x19b80cf037814009a04c823810e01e, 0x4480de058028013e096048823811001e, 0x66e013c01e, 0x6c8b58e16007002000c205a02c014004001f, 0x3645ac70b003800f206102c814004001f, 0x2080fc06e01f, 0xa0020008203e01a80c0052020, 0xa0020008203e01e00e0060020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xdd583f01c008003081600a0020, 0xb0038010006102f01700a0020, 0xb0038010006102f01700b0020, 0x1ac80b003ac1c00dd068024411008704001840b0020, 0x184082021, 0x1f80dc066027, 0x1bc0ce027, 0x388104062029, 0x1a140758104062029, 0x2080e406e029, 0x3c8104072029, 0x348194092029, 0x1b5007581e40d2029, 0x54829c14a029, 0x7482a414a029, 0x7482a414e029, 0x7482c4152029, 0x960152029, 0x1a1405702b005c02c, 0x3e81c40da02d, 0xd370aa81740ae056010407a02e, 0xb802000e2068030813c06002f, 0x2080fc06e02f, 0x1bc07e02f, 0xb802000f2071033814009e030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x1d80dc06a033, 0x3b80fc06e033, 0xfc076033, 0x3595a1505b02d006c034, 0xda02f01700b50590290128034, 0xda03d01780b805a82c8128034, 0x34dc0ba05a02b8158034, 0xd216854168034, 0x10407a035, 0x3e81e40ea035, 0x99016a035, 0x34dc0ba05b02b8158036, 0xcf383ac16c036, 0x2080fc076037, 0x3f810407e037, 0x3c81dc0ae037, 0x3c81dc0ce037, 0x3f81e40ee037, 0x1b2307582000fa07903401600ae038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x60810407a039, 0xd37690417403a, 0xd65690c17403a, 0x15509380fa03d, 0x17e03f, 0x4e2040, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x1f00f00758380102041, 0x18a045, 0x2f813c096047, 0x1bc0ce047, 0x1dc0ce047, 0xd4e69b4190048, 0xd6569bc190048, 0x30814409a049, 0x30814409e049, 0x3081640a2049, 0x3881840a2049, 0x1e00eb04801840a2049, 0x3081640ae049, 0x3645ac703081680b2049, 0x1ac903081680b2049, 0x3c81840b2049, 0x192049, 0x17c0b604b, 0xd9103ac122088030817c0b604c, 0xd646a6c3980eb06e031011804c, 0x3b01b80d006683281820a9050024812204c, 0xfd075834019a0b0050024812204c, 0x6a743980eb06e034012204c, 0x6b203981c4075836c12204c, 0x353a1cc075834018804c, 0x1fd07583781b80db06a033419004c, 0x6a744420eb06a034019004c, 0xd646a6c19804c, 0xd656a7419804c, 0x3881840a204d, 0x1840ba04d, 0x3881b40ca04d, 0x9c419a04d, 0xd9103ac1a00c9058028012204e, 0xd646a6c19c04e, 0xd656a7419c04e, 0x3881840a204f, 0x30817c0b604f, 0x5801c008003081780b0050, 0xd646a6f2ec19006082a414009204381c40c2051, 0xf0075837c1b60c806082a4140051, 0x1e00eb0700338190051, 0x1a2051, 0x1b22d6381680ac054, 0xd6481680ac054, 0x35edac706b03500ac054, 0x1d40b2055, 0x3c81d40ca055, 0xd6481840ba056, 0x17c0b2057, 0x3c81840b2057, 0x1ac903c81840b4059, 0x1b2059, 0x1840ba05b, 0x3f81840be05b, 0x1ec0be05b, 0x35edac706c832413205b, 0x1f40c205d, 0x1ba05d, 0xd646a6f370091047821c0c205f, 0x1be05f, 0x37560fc04001e80e8061, 0x36a1b2107303900cc064, 0x36a5b2307303900cc064, 0x1d40da065, 0x3e81e40ea065, 0x1d2069, 0xdbe07c01d60d006482c0152070, 0xdbf6c8c1e0070, 0xdbe6d3c1e0070, 0xdbf6d441e0070, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0x1d6073, 0x1ea075, 0x1ee077, 0x6b241f0078, 0x1f2079, 0x1bab07c03c41d60d006082d016007c, 0x37561fc08003ac19a07c, 0x6eac3f810007d03b01aa07c, 0x15507f02000fd07a03b01b807c, 0x6eac1f807c, 0xab01fa07d, 0x6eac1fc07e, 0x202081, 0x1560aa84400d805c02c01520a004c8244110087, 0xcc03601700a004f8264110087, 0x548264112087, 0xf107583a01a00b80580264122087, 0x7883ac1d00c90580264122087, 0x6401a00cf05802a4122087, 0x1d60dd0678324122087, 0x126087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x7381dc0d0067832812e087, 0x3300d805b82a4132087, 0x5b82a414e087, 0x39c0eb06f034019e087, 0xc803041520a00488238118088, 0xb8058028013609904b024411c088, 0xcc03041520a004c8258128088, 0x3300c105a826412c088, 0x3300d805c026412c088, 0x6601b00b50548280132088, 0x1d608b, 0x33412208d, 0x13608d, 0x1ba08d, 0x6082c4152091, 0x688334192091, 0x68833c192091, 0x78834419a091, 0x78834419e091, 0x11083ac1bc0dc06b0350134092, 0x43a0f206d03581a8092, 0x2d4132095, 0x13306d81ec0b805b82c814c096, 0x304142099, 0x6082e4152099, 0x6c8354192099, 0x6c835c192099, 0x7c8364192099, 0x7c83641aa099, 0x7c83641ae099, 0x1ac907c83681b2099, 0x1a407202d01580a5, 0x7883041620a9, 0x7883a41920a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x1d60ad, 0x1d60af, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0xd902e81680b3, 0xd903ac16c0b3, 0x3e80f807a83901a80b4, 0x30417a0b5, 0x7c83d41aa0b5, 0x1d60bb, 0x1560aa81fa0bd, 0x8083f41e20c1, 0x8083fc1fa0c1, 0x6a83341920c5, 0x7483641920c5, 0x7483441920c7, 0x7a01f00f007483981c80c8, 0x7483641a20c9, 0x1d60cb, 0x3741aa0cd, 0x3f41ba0cd, 0x7c83d41d20d9, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x34d80eb, 0x6df36460eb, 0x369c0eb, 0x6eab6fa0eb, 0x36fe0eb, 0x8083fc1fa0f1, 0x5560fa, 0x37ae111, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae171, 0x37ae179, 0x438191, 0x440191, 0x452191, 0x438199, 0x440199, 0x450199, 0x43a19f, 0x4421a5, 0x4421b3, 0x4501b3, 0x4421b5, 0x4501b7, 0x44a1c5, 0x4421cd, 0x4521cd, 0x43a1cf, 0x4401cf, 0x4401e9, 0x4401f1, 0x4521f1, 0x4421f5, 0x4381fd, 0x4421fd, 0x4481fd, 0x4501fd, 0x4b224f, 0x9c04c8259, 0x4ce259, 0x55a259, 0x3371977, 0x33cd9b9, 0x3481a15, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3645af7, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x1acb, 0x36a60f2, 0xdbe6b204520eb06483041600a9050021c0c2051, 0xdd58ab033216007c03ac1c00d606a03241820b0054828010e08003c01840b0020, 0x6b203980eb06482440c205d, 0x1ac80c803ac1600a004401840a2049, 0xd646a6f3701900b003801820a904c824410e08003081600a0020, 0x37561fc08003d01d607c, 0xdebeeac4c80eb070030416e0a904c821c0c2029, 0x1ac8d4de6e045219e06482e01600a6050026412c091044021c0c205f, 0x22107582f01700b605a8290128034, 0x1ac907c03ac1c006102c0140082029, 0xdeb83e01d60e807003041600a904c821c0c20580280120082029, 0x22107a03ac1780b805b02d4128034, 0xd6483c01d60d606a03381820a905002480c2051, 0x3757b2308083e41d60c10400140082029, 0x8803ac1d00d806082d01600a904c821c1000610240104068029, 0xdd5eb242c00f807583801b00c105c02d813208804382000ea06102c814006a020, 0x1ac90bc03e01d60d905b026410007502400e006a029, 0x6eac5582210b003d01d60e006b035012a09204001840b0020, 0x7803ac16809204801840a2034, 0xdebeeac4c80f807583801b00c105c02d8168099048022010e0800308140082029, 0x4401f00eb07002400c20580280104052005, 0x1bd7dd589901d60e807003041520990438184090029, 0x1bd7dd5eb244c810007583801b00b805a02c01520a004c821c1000740308140092029, 0x1ac907c03ac1c00610280124082029, 0x3e20eb07403601700b00548280132087, 0x1bd7dd5eb205581fc08003e41d60c103e0124052005, 0x1bd7dd589901d60e807003601820a904c821c0c2029, 0x6f5f7560eb070030415209904382000c20580280124082029, 0x7883ac1d00d906803201700b004c821c098010, 0x2c00f007583801820a904c821c10006102c0144092020, 0x6f5f7560eb07403801b20c1054826410e0800308124082029, 0x6b241d60e006c82640c20500248104052005]
def ts : List Step := [⟨0x6f5f757ac815604001f20eb07403641820b004c824410e07c0380140092029,33,0xa1006a0050054800c001a03ac03d01280246048406c012d025804a80ad00e001c2044007f00ff020404000808109027204dc09a81050180000c0000097⟩, ⟨0x37afbab15603ac1d00e006c83041700b004c821c1020610280124082029,37,0x650050004800b00040102003803f008501aa035805e006302c204400888112026a041401700730006025c05c006200c0005c0990133020804d809c0160000a000008600ce⟩, ⟨0x6f5f7560eb07403801b20c1054826410e0610280124082029,17,0xd202c4005c0990133020804d809c0160000a04300670000026200ec06e015f⟩, ⟨0xfd07583a01b20b8058028013208703801840a2049,14,0x3f013a00f0029c037015d021204d408280c000e6023400c806a⟩, ⟨0xdebeeac4c80eb07403801820a904c821c0c2029,16,0xdc0390069016402c602d4030006202be056c0ab005f025e00ec06d80dc⟩, ⟨0x13206d01820b805a82c8148099,4,0x9203bc02780d9⟩, ⟨0x6f5f757b2313207f01f20eb074830416c0b405482000e205002400a4040005,33,0x3c026800f402d81460080011c056801b004c00180048007009a00cc025805000d20538073010e021e03a007480f100860294018805f025e00ec089813f⟩, ⟨0x37afbabd6489641f00eb07003601820b805b02d013208804382000fa07103781b40c20590280104070030,33,0x5c00a40130024003c02a001040500027007a02d802e810f01d003a4078810b020604c4097009a0056024c04a802e0224025805581020158041809d013f⟩, ⟨0x37afbabd6489904420eb07003601820a904c821c1000710308140090029,45,0xee0166051807a00b502d002dc04c802b0126025804a8034029402ac0b38044008600c4089011301fc0408080010301580000017005f025e00ec05d80a5020c04e8095812902cc03b408e8147023e00e00b280dc⟩, ⟨0x1bd7dd5eb244c822107583801b00c1054826410e0800308140090029,38,0xa80006000e013401a004b029402ac03480e701ca029c0b4816601da047c08e810e022403a007480f1020402b00848000005c017c097803b017603700a3803802ca041809d013f⟩, ⟨0xdebeeac4c822007583801b00c1054826410e0800308140090029,27,0x410034813301cc04c80aa0018019a02e408c810b0206030009880db017603700a3803a02ca0014000005f025e00ec086013f⟩, ⟨0x6f5f75626407583801b00c1054826410e0800308140090029,61,0x1001ee0084060801d0044009402f0026006404d004f009f00b600ac0228143003605500048007009a00cc09980e6009601400820068026c059809c00ed02d4048808f811d02d60438087811201d003a40788135020a0004000002e00be04bc01d801e01b602ec06e0147007400e401c0165⟩, ⟨0x36fdac907482a40f0070,4,0x1ce029c057813a⟩, ⟨0x7583a41c00a90408184090041,10,0x3180e501cc01a009c016d00c201800828109⟩, ⟨0x35922ac07c83ac1d20d806082c015209904381840a2048,29,0xfb00fa01dc05c8017026404cc03f810401000068034006902da039805800ce020003e808281090216040c06000db01760370046813f⟩, ⟨0xd3705001d60d806802d81680a0048821c10004101800a4040018,11,0x74012805e004c04cc0258050020803a007480f1⟩, ⟨0x13205001d60d8068030416c0b00548290132091043820009c04c02400c0052020,23,0x1a405f8079010c04d80b8016601da048808f811d0172042c081813100be04bc01d801e01b602ec06e013f⟩, ⟨0x1bd7dd5ea744c822107c03c01d60c906082e016c0a404c824010e08003c81840a204c02080dc060029,31,0x3d005b8146016a014c0270026000c001c02680ee02a603d40b3007b01da04a4091011f023a04ac087010f01fc0300000002e011a00d003f813f⟩, ⟨0x1bd7dd5ec8c4c80f807803ac1b00c105b02c01520a404c821c1000790308144090029,32,0x1880330092811902e40218034813600a204100998132003005c40400087003400c4053810f020203e808480c0005c017c097803b01760370046813f⟩, ⟨0xdd5e9b84c824e09a03e01e20eb06803041680b003c80e0052005,11,0x18003804e00ba012c05880e801d203c40858103⟩, ⟨0x4c80eb06c030416c0b50548290132088,8,0x232052406680ef009e036406d80dc⟩, ⟨0x1bd7dd5eb244c80eb07483601820b6054826410e0800308144090029,21,0x6902e803940b98034015e05bc09d010e000004c4097005f025e00ec01d008d02ea00e005d813f⟩, ⟨0x1bd7dd589901d60e006c03041520990438184090029,46,0x88002005e00600130170006404d002d8045003604c80048007009a00cc099804b00a0041009b013802ec05d4046816c021a043808780e801d203c40600000005c007806d80bb028e029401c016e02ca017c097803b⟩, ⟨0x1babd6483ac1d20e006f03701b20c105482640c20500260120082029,23,0x1fc03e00b400d003f4071014e01c003980a5013a020004140858103016c00a80b7002e012e04c401d813f⟩, ⟨0x6f5f7560eb07483801b20c1054826410e0610280120082029,25,0x7802aa03e4073006800fc04e00bc009f010202740448029005404300890135020a0300000002e01b600e80b70097⟩, ⟨0x1ac907c83ac1d20e006c830415209904381840a2048,17,0x12500fa031c040008b011801a00b680e201c0039c07300b0020a042406d808d⟩, ⟨0x13208841d60d006203041700b60520264098034,11,0x12c09b016600f603b4091011f023a03a007480f1⟩, ⟨0xd6489901d60e906c83241820b605802a414809904381840a2034,24,0x196054c06200be024a046408b017b0100053405380de01ba03d8072810101f4042406000db01760370046813a⟩, ⟨0x1babd6489902f00eb07483801b20c105b02a41320870308144090029,46,0x8500ea01f002d409381260148053005b80a201de036402b005500960140034817c02a202b402c0059006802bc0bd013a01d003a407880fe01fe0400080814002040370052803a007005b802f812f0076025c046813f⟩, ⟨0x1bd7dd589904420eb07003041520990438184090029,63,0x3280a100c100b200880230025004c00c809a005b008a006c0a90009000e0134077004b02cc03b4094811f023a0438087811201fc03000000131005c036c05d80dc014a00e801c016e012e039806e80de00d0041409981040066014009b013802fa05e40bb8165022803c40a380e801d2017c097803b⟩, ⟨0xdebeeac4c80eb07003041520990438184090029,55,0x24804700a100a8015404d805800b204ec05580a9014e02980450127022c05f80990033026603940730050020801a009b013802fa02340bc809702ee05b808a00e801d203c407f00ff020402b00848139026e04d408280c000be04bc01d80db028e029401d0165⟩, ⟨0x37afbabd6489901d60e006082a413208704001840a0029,50,0x2d001100100028009806600600288051801f02ae01100218031005605380b6809300e2056009d010d0220044808980fe01fe04240a00102005c036c06e00a50074000c000006f00e405d404b815c02fe017c097803b007005940a380bb⟩, ⟨0x1bd7dd589901d60e006082a413208704001840a0029,38,0x178011004c00c809a005b008a006c0048007009a00cc0258050026c04e00c00175012e0570086810e021e03a007480f1005c017c097803b0176051c052803802ca000c0bf8000⟩, ⟨0x6f5f5920eb07482a410007d03801840be0580248104052005,30,0x9800800ce007c051008f0148015c007805800b200d00b6813a0220045007f00ff02120500081002e014a000c04e005d025c00ec0858103⟩, ⟨0x6f5c1d60e907002a414008804382000fa0610288124082029,19,0x4900638115010a05100c1009f005802700890135020a0000017003a011a01ac036006d⟩, ⟨0xdebeeac4c80eb070030415209904382000c2029,33,0x12701d4052402780d901e603c805880b50306039c0af006c011a060408901000202042c0818131005c017c097803b01b602ec06e0147007400e00b2817f⟩, ⟨0x37afbabd6409902000eb06c030416c0b0054829013209104381f0092029,22,0x3f00b2001604ac02580b902ea03a007480f10216040c09a8105000004c401d80db0176037009b0138⟩, ⟨0x37afbabd6409902000eb06082d81600a9052026410e07c0340140092029,30,0x91812d00ec033c05900fc00c801f800a800c012e061400b8005021804400670135020a017c097803b0006000005a81320266041009b0138⟩, ⟨0x6f5f75626407583801820a904c821c0c2029,34,0x3c007e002e01a800c808d030c04c80998104026c04e00b680b500c2018003100b8030805fc01c003a014a05940a380ce021204d408280c000be04bc01d80db⟩, ⟨0x6b235379b806c03241700b705802a4140099048821c0c205f,8,0x290046c08d0118018a031806100bb⟩, ⟨0x6b204c80f907583601920c1054829413209104381840be029,43,0x35c06880d0018603200a40117023603c008d011800940334077804f01b2038c01b80e801fc030008e011f013e027807681880266041009b0138026a041408e80b901a4036c06e010b020604c401d80bb⟩, ⟨0x6f5f64426407583a01b00c105a02a413209104382000c205f02c8120060029,38,0x44008e010a024406a0006000e01340b8014f021804380878137000000b800f0094006601400c400d200d004cc08200dc01b604d408280f1026c04e009d00e801d2017c097803b⟩, ⟨0x6f5c4c80eb07403801b00c1054826410e0800308140090029,56,0x18200880a40024023602a808d0118031200dc06681750314062001580290286048805c8112020402b00858103027a04dc09a8131005c036c05d80dc006202a005e8068020a034800b8005000004300990133020804d809c013a027803380840187020e017c097803b⟩, ⟨0x37ae26407583a01c00c1054826410e0800308140090029,23,0x52c06f8097031601a008280d2002e0014000005f025e00ec08601320266041009b0138027404f00c380ce⟩, ⟨0x6c881d60c9058028012204e,6,0x6a0084010a04d4082813a⟩, ⟨0x1bd713203ac1c00c1054826410e0800308140090029,66,0xe80d30048025c02f007e00b0009c04100a3007c028401f8042031a010c0188034015002a807280e6014a06300690017000a043008781120226045007400e901e2033807f00ff020402b00858103027a041c09c8137026a0000017005f025e00ec00f00db027c04200990133020804d80340138027404f00c38105⟩, ⟨0x37afa6e0cc03ac1b00b805482801320870400104052020,26,0x9a003200b6009c02280250036002402680330044012c028001c01740334062810e021e03a007480f1000002ec0998104⟩, ⟨0x6df359022907583241820a9050021c0c2051,14,0x5400e40114050408b8107026a041406001320266041009b0138⟩, ⟨0x99836c1b20cc03d81820ba05b82a4132087,7,0x3b006580da018c030805d80dc⟩, ⟨0xdeb89901d60e006082a41320870400184090029,53,0x920142024002a805400a00644057005800b200d801a00aa01bc037406f8097031e047808d01200320063808a00e801d203c407f00ff020402b009e8107027204dc09a8130005c017c097803b01b6037009d813e021004d80340138027404f00c38105⟩, ⟨0x6f5c4c80eb07003041520990438184090029,29,0x15901be03ac07200aa015005b80308060017006480340102020004040560105027a041c02f812f0076036c06e0108027004e809e0187⟩, ⟨0x1bd7d9109c41d60e0048822010006102d8140092005,12,0x2c0034002008300e801d4015809802220448017005f⟩, ⟨0x37afb2213883ac1c00c1054826410e0800308140092029,34,0x1000c90236030408a809e013e00880a28089004601c00ca00d2002e00140860112019c04dc09a8105000000b802f80db017603700990133020804d809c013a⟩, ⟨0x1bd7d9109c41d60e006082a41320870400184092029,26,0x3b802d00fc005c035006c003202340ca8112019c040007d0135020a0300017005f01b602ec0990133020804d809c013a⟩]
def os : List (Nat × Nat) := [(353,0x6f5f757ac815604001f20eb07403641820b004c824410e07c0380140092029), (354,0x37afbab15603ac1d00e006c83041700b004c821c1020610280124082029), (355,0x6f5f7560eb07403801b20c1054826410e0610280124082029), (356,0xfd07583a01b20b8058028013208703801840a2049), (357,0xdebeeac4c80eb07403801820a904c821c0c2029), (358,0x13206d01820b805a82c8148099), (359,0x6f5f757b2313207f01f20eb074830416c0b405482000e205002400a4040005), (360,0x37afbabd6489641f00eb07003601820b805b02d013208804382000fa07103781b40c20590280104070030), (361,0x37afbabd6489904420eb07003601820a904c821c1000710308140090029), (362,0x1bd7dd5eb244c822107583801b00c1054826410e0800308140090029), (363,0xdebeeac4c822007583801b00c1054826410e0800308140090029), (364,0x6f5f75626407583801b00c1054826410e0800308140090029), (365,0x36fdac907482a40f0070), (366,0x7583a41c00a90408184090041), (367,0x35922ac07c83ac1d20d806082c015209904381840a2048), (368,0xd3705001d60d806802d81680a0048821c10004101800a4040018), (369,0x13205001d60d8068030416c0b00548290132091043820009c04c02400c0052020), (370,0x1bd7dd5ea744c822107c03c01d60c906082e016c0a404c824010e08003c81840a204c02080dc060029), (371,0x1bd7dd5ec8c4c80f807803ac1b00c105b02c01520a404c821c1000790308144090029), (372,0xdd5e9b84c824e09a03e01e20eb06803041680b003c80e0052005), (373,0x4c80eb06c030416c0b50548290132088), (374,0x1bd7dd5eb244c80eb07483601820b6054826410e0800308144090029), (375,0x1bd7dd589901d60e006c03041520990438184090029), (376,0x1babd6483ac1d20e006f03701b20c105482640c20500260120082029), (377,0x6f5f7560eb07483801b20c1054826410e0610280120082029), (378,0x1ac907c83ac1d20e006c830415209904381840a2048), (379,0x13208841d60d006203041700b60520264098034), (380,0xd6489901d60e906c83241820b605802a414809904381840a2034), (381,0x1babd6489902f00eb07483801b20c105b02a41320870308144090029), (382,0x1bd7dd589904420eb07003041520990438184090029), (383,0xdebeeac4c80eb07003041520990438184090029), (384,0x37afbabd6489901d60e006082a413208704001840a0029), (385,0x1bd7dd589901d60e006082a413208704001840a0029), (386,0x6f5f5920eb07482a410007d03801840be0580248104052005), (387,0x6f5c1d60e907002a414008804382000fa0610288124082029), (388,0xdebeeac4c80eb070030415209904382000c2029), (389,0x37afbabd6409902000eb06c030416c0b0054829013209104381f0092029), (390,0x37afbabd6409902000eb06082d81600a9052026410e07c0340140092029), (391,0x6f5f75626407583801820a904c821c0c2029), (392,0x6b235379b806c03241700b705802a4140099048821c0c205f), (393,0x6b204c80f907583601920c1054829413209104381840be029), (394,0x6f5f64426407583a01b00c105a02a413209104382000c205f02c8120060029), (395,0x6f5c4c80eb07403801b00c1054826410e0800308140090029), (396,0x37ae26407583a01c00c1054826410e0800308140090029), (397,0x6c881d60c9058028012204e), (398,0x1bd713203ac1c00c1054826410e0800308140090029), (399,0x37afa6e0cc03ac1b00b805482801320870400104052020), (400,0x6df359022907583241820a9050021c0c2051), (401,0x99836c1b20cc03d81820ba05b82a4132087), (402,0xdeb89901d60e006082a41320870400184090029), (403,0x6f5c4c80eb07003041520990438184090029), (404,0x1bd7d9109c41d60e0048822010006102d8140092005), (405,0x37afb2213883ac1c00c1054826410e0800308140092029), (406,0x1bd7d9109c41d60e006082a41320870400184092029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 353 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x32f994cc9662330a1848c2060d3051804be25e62f01754ba857d2b9141c9f04f627893b89d24e725812948ec4622301160890440216102475c3731a60c5c61c2ef17709983aa1d40e9073c38614f093049023a0fd07c83bc1d20d205f82e415e09003d01c0056028 else (if page<2 then 0x4a5252528c9454a124e9270935499a4b922c90647ba3a11ca8e447123751b88da46c23591a48d1461230516e8ab43b21850c085e42b20950087c93e41ea4f4079f3cc1e00efc77c3bb1dd0ec67623a61ce0e3a6fb37a1bbcdd46d936a1b44d9269b34d1a3ccd0664 else 0x63731ad8cec65621b0d9866c0e5f9af7578ebbe5dd2ee1742b815be2dd96e2b635ac2d5d694b495a42d0d600ae25702b35598aac529a925484a34513a88143ca1b50927fd3de9ee4f3a7893b89cf4e527253889c34e126c133a9934c6a6253109874bfa5892be956)) else (if page<4 then 0x88b443a1a308784241da0b3052820c0aa04b01a80b3ff1fcafaa7d23e69f28f8f7bc3ddded8f5579dbcd5e68f1d77139c5cdee6d734b99dccce55728b88dc14ddc6e93731b94dc46e1b6e5ab0d4a6a43489994cc7662b2e595eca76533249914c8363db1e98f2c6f else (if page<5 then 0xa13cdae6d53699b34d8e6c335f9af4d766b73579a74d3266332e9964c966253119884c3e5f12f49794b825852c195f4af254b28e9434a0a501268930c97a4b925b929494249f22790a47ee3b71cd8dd468231b1668a6c4fa26513189844ba25912a893c49a24b124 else 0x1533a9954c6a6152fa96d4aea53527a90546aa31513a88d436a17501a8053d69e34e9a74539e9c54dba6bd34a96f4b6a57d232907428))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 63, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4977 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 319) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4977 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4977) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.u13Bank11631) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg319 : ∀ k : Fin 2, 5116 ≤ seedRef (319+k.val) ∧ seedRef (319+k.val) < 5224 ∧ seedMask (319+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (319+k.val)-5116) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 319 ≤ i) (hi : i < 321) : 5116 ≤ seedRef (i) ∧ seedRef (i) < 5224 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5116) := by
  have h := origin4Pg319 ⟨i-319,by omega⟩
  rw [show 319+(i-319)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5116 ≤ i) (hi : i < 5224) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh4) (i-5116) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5116+(i-5116)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt4 (i-5116) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg321 : ∀ k : Fin 2, 5224 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 5290 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (321+k.val)-5224) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 323) : 5224 ≤ seedRef (i) ∧ seedRef (i) < 5290 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (seedRef (i)-5224) := by
  have h := origin5Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5224 ≤ i) (hi : i < 5290) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh5) (i-5224) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5224+(i-5224)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt5 (i-5224) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg323 : ∀ k : Fin 10, 5290 ≤ seedRef (323+k.val) ∧ seedRef (323+k.val) < 5359 ∧ seedMask (323+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (323+k.val)-5290) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 323 ≤ i) (hi : i < 333) : 5290 ≤ seedRef (i) ∧ seedRef (i) < 5359 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5290) := by
  have h := origin6Pg323 ⟨i-323,by omega⟩
  rw [show 323+(i-323)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5290 ≤ i) (hi : i < 5359) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh6) (i-5290) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5290+(i-5290)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt6 (i-5290) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg333 : ∀ k : Fin 20, 5359 ≤ seedRef (333+k.val) ∧ seedRef (333+k.val) < 5428 ∧ seedMask (333+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (333+k.val)-5359) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 333 ≤ i) (hi : i < 353) : 5359 ≤ seedRef (i) ∧ seedRef (i) < 5428 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-5359) := by
  have h := origin7Pg333 ⟨i-333,by omega⟩
  rw [show 333+(i-333)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5359 ≤ i) (hi : i < 5428) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh7) (i-5359) := by
  simpa only [show 5359+(i-5359)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25FreshAt7 (i-5359) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5428, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs321 : i < 321
  · by_cases hs319 : i < 319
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
  · by_cases hs323 : i < 323
    · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin5Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs333 : i < 333
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25Fresh8]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.u25State8]
  by_cases h : i<5428
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5428 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5428) hj
    change Sat f (wantedMask (i-5428))
    rw [q]
    exact outGood f good _ hj
