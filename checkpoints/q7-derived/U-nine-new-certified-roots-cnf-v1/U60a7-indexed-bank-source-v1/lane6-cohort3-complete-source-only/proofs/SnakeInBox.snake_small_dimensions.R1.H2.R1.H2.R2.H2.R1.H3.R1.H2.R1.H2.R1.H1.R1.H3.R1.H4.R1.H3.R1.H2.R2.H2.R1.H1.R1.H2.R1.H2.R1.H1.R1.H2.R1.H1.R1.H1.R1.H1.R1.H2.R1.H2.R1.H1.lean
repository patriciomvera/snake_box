import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xdebe6e810c0500208038018008, 0xdeb813c09a030010007c018008, 0x1bd7cdd097410c0800280104070008, 0xdeb82a40c2009, 0x13405a00d, 0x14c06601840be059027813408800f, 0x37ae07d03080b403a014, 0x2c80e4032015, 0x12a015, 0xf906482a414c0a004c8258050018, 0xcc03601700a004c8250110018, 0x19bacc686601b00b705a8264110018, 0x6a41ea0e807203601920b8056826411a018, 0x6798130018, 0x6a68130018, 0x19bacc686601ae0c905c02d4132018, 0x492018, 0x2080e4052019, 0x6a6b4241400588200052019, 0xd1f05001800b4040010405a019, 0x2080e406a019, 0xcdd046013008602c010406a019, 0x2080e406e019, 0x4c8164072019, 0x25c1240380072019, 0x2800710308104076019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x1a9acdd00e803c01c, 0x679803c01c, 0xcdd663413801c, 0xd4d050018008003e80e004001d, 0x2080f405a01d, 0x28008002080f806a01d, 0x4900e0060010407a01d, 0x5801c0080030817809a01d, 0x17c07e01f, 0xa0030010004101a80b4052020, 0xa0030010007d02080d4052020, 0xa0030008203e01b80d405a020, 0x337598d0a0030010007f02080e005a020, 0x37adb930a0030010c08002080e005a020, 0x96028008002080f006e020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x6a682800c004000f8078020, 0x1a1212405001c00c00560200082020, 0xb0038010006102f01540a0020, 0xb0038010006102f01700a0020, 0x35359ba12405001800b604302000fa020, 0x184082021, 0x6a01700a90530290110028, 0x33cc1a805c028c132028, 0x6a01d00b805a82a414c028, 0x6798162028, 0x4b2028, 0x15005c00e2065030810405a029, 0x15005c0100071033814005e029, 0x2080e406e029, 0x1b66cf403a810c07903501a4074029, 0x15005c010007f038819c0a0029, 0x36cc0a303881a80d2029, 0x960152029, 0x68f81700a304e826406802c, 0x4001fa0f907403601700ad054828c11002c, 0xcdd096014602c, 0x6b01d80bc05682a814802c, 0x6a6815802c, 0x684816202c, 0x4ba02c, 0xcf3050018008002080e005e02d, 0xa0030010006102080e006a02d, 0x2080f406a02d, 0xd1f05001800b4040010407002d, 0x3e810407a02d, 0x19ba0a0030010c07f030817c08202d, 0x6d9c2e00f004001a009a02d, 0x3e81c40da02d, 0x6a6815c02e, 0x82031, 0x6d943680fe06a82e016a0b205682640f0034, 0x4001f20e806c03541780b50548290128034, 0x4420f805e02e016a0b0056828c130034, 0x6a683680f906a828c132034, 0x1b406a82e016a0b2056829013a034, 0x11083f81f20b805a82b4146034, 0x6a683680f405e02e0146034, 0xd4d6900168034, 0x4ca034, 0x2080e406e035, 0x2080f4072035, 0x36159e607c83dc0ac036, 0xd4d690016c036, 0x2080fc072037, 0x34241ae051810407e037, 0xd1f06d014609d04c810407a039, 0x37ac0b705181f0082039, 0x37ac0fe05b828c082039, 0x3535a4005b02d0082039, 0x9240b2039, 0x9640d2039, 0xdb367a01d408603501980c803a, 0x6a6b37603a, 0x6a6b47e03a, 0x2800c0040018408203b, 0x337614006002000c203b, 0x66e810c03b, 0x6f5810c03b, 0x7c836419203b, 0x82410007d03a01b00b803c, 0x17a03d, 0x684b3741ae05181fc08203f, 0x35341ae05b028c08203f, 0x17e03f, 0x6a68180040, 0x5c01e007103701a00c2041, 0x4081c40c2041, 0x36ca0f004081c80c2041, 0x1b9307c02040c2041, 0x1bd6dc982040c2041, 0x18a045, 0x6b1819804c, 0xd85663419c04e, 0xcf305801c0080030815c0aa050, 0x5c01e008003881b00d0050, 0xf004001c40d6050, 0x5c01e008003881b80d8050, 0x1c40c2051, 0x1ac806703300c2051, 0x6c281a8054, 0x3081640ae055, 0xdeb035810c056, 0x6c281ac056, 0x30817c0b2057, 0x600218100058, 0x1b2059, 0x4b217003e81c40ca061, 0xdeb6e4c2e00f003881b00d0061, 0x9601c2061, 0x1b6605181a80cc064, 0x1d40d2065, 0x1bc0d2067, 0x1d2069, 0x1b6407503981c806a, 0xf007303900e006b, 0x37ac06b, 0x3fc1e00e607201f00e4070, 0x3781b6507903c00e4070, 0x1f00f007303900f0070, 0xdeb03c010c070, 0x9904b02480f804001fe0f10740340160070, 0x7c02000f107703a01a0070, 0x36ca10107c83c81c2070, 0x36ca0fe07e03c81e0070, 0x6d9c1e0070, 0x542070, 0xdb367a010c073, 0x1ea075, 0x1b9307c01f80f8078, 0x1b9307e03e00f8078, 0x1bd607c03981c8078, 0x6d9c4c825c12404041e4078, 0x1b9307f03f01f0078, 0xde06e4c1f0078, 0xdeb03f8146079, 0x1f2079, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0x1fa07d, 0xdeb6e4c1fc07e, 0x6f041fc07e, 0x1fe07f, 0xcc60248114086, 0x6a68144086, 0xdb303501a2086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x3724086, 0x7a03a01c20d50668324128088, 0xcf309203300d805c026412c088, 0x6a01d00b805802a4146088, 0x9603500e805c02a4148088, 0x7201d00d8068032418c088, 0x324152089, 0x353408b, 0x6b01d80bc05802b414608c, 0x3534093, 0x6a82d4132095, 0x7b835c18e097, 0x492098, 0xdb02f81700b7059029813e099, 0xd4d66e8142099, 0x4421f808003e41d00d805b82d4146099, 0x1f808003fc1f20f106b82e0152099, 0xfc04001f20e806a82e016a099, 0xfc04001fa0f9074036016a099, 0x7c8364192099, 0xcdd663413c09c, 0x6b01fa0ec05802b414609d, 0x14a0a3, 0x14e0a3, 0x6a01f20c905c02b41520a3, 0x7e83e41c20c905a82c01520a3, 0x10007c83d81b00c905c02c01520a3, 0x6a01f20c905c02c01520a3, 0x1560a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0x1e60a3, 0x6f5b47e0a3, 0xff07c83541920b505802a414c0a4, 0x6a01e20c905c02a414c0a4, 0x6d81ec0be05c02dc1640a6, 0x2c415a0a9, 0x3c41620a9, 0x9601620a9, 0x7201d00d806803241880a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x7c83a41920a9, 0x4ba0ac, 0x7e82f416a0ad, 0x1620af, 0x4ca0b4, 0x7c83d41aa0b5, 0x3ec0fe07b83981ac0b6, 0x7f83e41ee0b7, 0xfc04001fe0f907403601ae0b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3f41ea0bd, 0x4041fa0bd, 0x4041fe0bf, 0x26412e09201c00c0, 0x6a83341920c5, 0x6b833c1920c7, 0x3c41a20c9, 0x7c83841b20c9, 0x7e83e41ea0d5, 0x7f83e41ee0d7, 0x8083fc1f20e1, 0x22107f03f01e40ea, 0x22807f03f01e40ea, 0x23007f03f01e40ea, 0x22808083f81e40ed, 0x3f41ea0ed, 0x4041fa0ed, 0x5420f0, 0x8083f41f20f1, 0x8083fc1f20f1, 0x4041fa0f5, 0x4041fe0f7, 0xdeb6e4c1fc0fc, 0x37ae119, 0x410141, 0x420141, 0x37ae141, 0x37ae14d, 0x37ae161, 0x422171, 0x37ae171, 0x438199, 0x440199, 0x450199, 0x45a199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4421ad, 0x4461ad, 0x43a1af, 0x4421b5, 0x4501b5, 0x43a1b7, 0x45a1c9, 0x4461f1, 0x43a1f7, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0xa844b8248, 0xa804b8258, 0x542259, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x35e9ac9, 0x3615af5, 0x37adb67, 0x37adbc1, 0x37adac60cc85c01e00b004301a00c2050, 0x6f5b58c17007802c010c08003781b40d0067, 0x37ada9a06c03541700a904c8218072029, 0x35340f806002180c2058, 0x36140c805c02a410c061, 0x1a9a0db06b81ae0b8051826408203f, 0x1b0a0e403a01920a904c81f40c205d, 0x36159bacc6866017009904401e40c2059, 0xd4d09602e00f8078021810007803881a00a003a, 0xdebec2b3741c807403241300860308160070030, 0x2a011087e03e010007c83c41d40d806482e01520a3, 0x36140c105c02a410c061, 0xd4d679b3741b60a003fc1f00f1077830017008604001e00b2020, 0x1b0acdd66342800c005c028c13208803c81840b2029, 0xdebec284b20f805c02a410c061]
def ts : List Step := [⟨0x6f5f61410007f83e01e20b8054826410c061,51,0x2140998086005c00c4040004b0268026004f813a015800cc0820123024a01a004580420228045c08601180232043806e00ee026a019c034810200ee02cc0398131027204280880034007e04f006500c9015c02e409900ad017802e80940129⟩, ⟨0x37afb0a08003e01e20b8054826410c061,43,0x7c011806000c800b80148070015604f40520135015a02f005d003302620494034008b0084019c034810200ee02cc0398139022a043408a010c0214044001a003f0278032805c8132019202b80940129⟩, ⟨0x1bd7d8504001f00f105c02a410c061,58,0x12001e000a0004000000400f4020403d80ec01da0208042801a0036003809f007901b4036c07700dc025404ac05680bc0174014001980880262040c082000302460494034008b0084019c034810200ee02cc03981390230044001a003f0278032805c8132019202b80940129⟩, ⟨0x6f5f6141c807403801920c0054826410007d030814005a014,15,0x9400e802e006200180258134006604100338069020401cc0940129⟩, ⟨0x1bd7d8503e01e00b8054826410c061,68,0xa20160041005b006000b802600700158027c0a000080014023c00b8090026c000803f0080012a04d40608127016402c005880ad017802e80680033011004c4082010600060494034008b0084019c034810200ee02cc0398139022a043408a010c023004280880034007e032805c8132019202b8094012901bc048007c813c⟩, ⟨0xdebec281f00f005c02a410c061,50,0x300a0003e037c02a80530028001c001008001040254009801a003800380a080de024003e405800b1015a02f005d00d00262000c03400d90084019c034810200ee02cc0398139022a043401a003f0278032805c8132019202b80940129⟩, ⟨0x6e4f5341b60d705002020ff07c03001700a304001e005a020,11,0xb8038804b01ac027c07e80ea015803280680073⟩, ⟨0x1b93d4d684b3741b60da06b828010107c03001700a304001e005a020,11,0x124017005700e003f007480ab0146050c0520073⟩, ⟨0x6f5f6140f805c02a410c061,38,0x7001c026a051009f81420214045c08a0115022004300868034008400fc09e012500ce01a00348102015a02f005d00c9019402b805c8132006604c403b80b300e604e40940129⟩, ⟨0x36140f805c02a410c061,50,0x27004500fa04b808280800202025809d803c01aa00d40878109026a029c00680ac0246007005281250142034c0360092024404b00a28077026202cc05900b0016202b405e00ba019203280570124024c049c05c813200e604e40940129⟩, ⟨0x36141f80da06b828010007f83e41ee0f106002e01520a304c81840b202d,14,0x2a00820050020c038805d010a03900618127006601cc0940129⟩, ⟨0x37afb0acdd04001e20b8054826410c061,49,0x5c00f80168041004a00b003c006280f5028e021c021008b00ea0200090809c0270039c073012701640348039813901ba04080820115021a04500860119021c047808880d50192032805700c6028c04c8091812500d001ac0940129⟩, ⟨0x46010107c83c81e20ea,3,0x3d407d00fb⟩, ⟨0xdebec281e20b8054826410c061,26,0x35007500ce02700a40138018c01cc09c8102021a0464087011e0292044406a8132019203280a300d2015c02c80940129⟩, ⟨0x1bd7d8566e81e20b80548218100061,38,0x10080002c047c04e005c0270039c00d8088010e01cc09c80dd0006043408c810e023c052408880d502640324065014601a402b805900bf001c0528091812500d001ac0940129⟩, ⟨0xdebec2b3740f105c02a410c061,45,0x56012e037801c005800b200600088015026e03bc0440138013801d40a5812700a001cc09c80dd01fe0360077010d0230044008c810e023c052408880d502640324065014601a402b805900bf001c05280940129⟩, ⟨0x6f5f6140f105c02a410c061,27,0x27009c001900da019c0a6000e0294052408f01190222043808680d50164032406500d2015c04c80398139025004a40a30102⟩, ⟨0x36159bacc684001fe0f907403241700b504c81840b2055,8,0x214047400780e5010a020c00d00c6⟩, ⟨0x36159bacc685002000ff07c83c01d00e607203241800b8051826410007203801840b2029,14,0x8a811b00a80310041014e00b0009c0498127006601cc0940129⟩, ⟨0x6a682000fd07c83a01b00b8054828c11002c,2,0x208044⟩, ⟨0xdebec2b37410005c02a413208604001c00c2029,43,0x2c085011d00ba031401d801100b000a40130150015602680a78094013a024004d8091016402c005880ad017802e806900ae0248049809380b9006601cc094012901ba04080a680c6028c04c80438139⟩, ⟨0x6a6828010007f83e41b00c906002e01600a90518200052020,13,0x2d007601c402e811401c8043006680b6024e02e403980dd⟩, ⟨0x1b0ad0966eb31a2590b805002000ff07c83c01920c005c02a414609904001c40c2059,37,0xb4017a038803d0082009a0538032808c01d6016002c80470074004001c802601bc013c009004501ae03800a90127017200cc03981280252037407c8123018c00e003f0080⟩, ⟨0x1a9ad0904001fc0f907503a01b00b8054828c11002c,6,0x8780f4016c054002280d2⟩, ⟨0x37afa9acdd09904900fe07c83241800b5054821810005001c00b4040008,22,0x7000cc0150013c07580ab0096011c0010029005802cc05700ad017802e8039810202460494034006b⟩, ⟨0x37afa9acdd04001fc0f9064830015209904302000a002d0148080030008,22,0x8f00c202160420005805d0076055400800ae015a02f005d00b901ba031802c8058004c01cc0810127⟩, ⟨0x6f5f6159ba12c84001700a904c8218100061,40,0xa402f403780820058006800b815600b000980aa01530100054401c0127016402b405e00ba019202b805c803300e60374081010600060534092806800d604a009480c6028c04c80438139⟩, ⟨0x1b0a0da06b82800ff07c83dc1800a304c81840b202d,14,0x2a00820050020c038805d010a03900788127006601cc0940129⟩, ⟨0x37afb0acdd04001700a904c8218100061,43,0x3005d801301d003dc06280f302b0039808f0114022a044806f0111021804340668120016e010806c8157010e02c805800c901a402b805c80730272037408100f9029a01a00358128025203180a30132⟩, ⟨0x35340f004302040c2041,12,0xec0274048009b012201d405900b0016204900930127⟩, ⟨0x3535a120a002c4100019,3,0x4801b8123⟩, ⟨0xdebec2b37410005c02a410c061,31,0xb402f80160228017008600cd016c056c00d800e02b202b805c803301ba051809901020110021c0ad014d00e604e4091812500d001ac0940129⟩, ⟨0xd4d68fb37598d0a003801800b8051826410007d02c80d0058020,7,0x80032001f01d601000230059⟩, ⟨0x6a6b47d9bacc685001fe0f9070030017c0b8051826411008003e8164052020,16,0x22e041c068800b00ba004402f002c005c012c0ae8058004e049c0398088⟩, ⟨0x35340ff07802180f8070,8,0x13a024c04d80b0016204900930127⟩, ⟨0xd4d08742800ff07c830017c0b80518200052020,9,0x2d007601c402e80d1022e04500938073⟩, ⟨0x6a6b42414007f83e41c00c906002f81700a90518200052020,8,0x20004801780ce019604300b00073⟩, ⟨0xd4d68fb37598d0a004041fe0f906483001700a90518264100020,25,0x1f00c00084016802b00e20174068811702280454086010d008400d001c016101d403c809380c9019402e40398125⟩, ⟨0x3535a1207603a01780b8054828c11002c,8,0x21c044c05b00430088011406480cf⟩, ⟨0xd4d66e828010107f03e41e00c906002e015208604001c0052020,38,0x65810f005e04580320057005200980b180fc01f003a4055809a0132025004e80900136024405900b0016202b405e00ba01a402b80920126024e02e403980dd010e0494034006b⟩, ⟨0x6a6b42410107f03a81d00b8054828c11002c,9,0x16301d203d8079810f021a02d802280d2⟩, ⟨0x6a6b4242a013206a02e014008083e41920b8054828c10007103501900a0029,12,0x118028801d0010009e004807000de019c032c06900a6⟩, ⟨0x6a6b3741700a004041fc0f907803241800b805482180c2029,26,0x2b80fc01d203cc08a810d02cc016401c802600fc02000b200d2006603e40ad007302ca0494034006b01ba02e405700b2⟩, ⟨0x35359ba0b805002020f907803241800b8054826410c061,44,0x18001c4039002200ae007c06380fc01d2032007b0117022803cc08a811201bc043c086010d024000dc01a003802ce058805900ad017802e806480ca01a0034805700b9006603e40ad007302460494034006b⟩, ⟨0x68f849014008083fc1f20d506483001600a90518200082019,8,0x8c03ac00980e101a803c806480ca⟩, ⟨0x6f5f6159ba05c02a410c061,37,0x140090015c07e00e901e605940b48115021a02d8041015b0034003805f816802b80494034006b0164034805700b901ba05180990102020c021c0ad014d00e604a00948139⟩, ⟨0x37afb0a05c02a410c061,10,0x33806902d405680a6810200e604e40940129⟩, ⟨0xdeb6c283ec1b40d706602800f907b839818e0c005c028c132088030816407202d,13,0xe300c402f80ac00b500e604a00948123024a034c0440064⟩, ⟨0xdeb6c283ec1b40d706602800f907b831c1800b804402180c202d,18,0x2e0016003600380b6002a016200cc0438078016601cc091812501a602b80940129⟩, ⟨0x36142090e403a01920a904c82000fa074038818408202d,4,0xdc04d0027004b⟩, ⟨0x37adb0a10487201f20f707a832418e0a904c82180e206102c810405a028,20,0x17c021000480830034020807800a802dc030406500ae025004a406e812d024401e0059809e⟩, ⟨0x6c282000f105c02a410c061,51,0x3f807800e50104021000d001b001c05bc080016d008400fc090809c0270039806d811e0232042808c011a02280454088810e0220043008680cd01aa036005900c9019402b805c80dd028c04c80910088010e01e00b580b300e604a00948139⟩, ⟨0x361414008003fc1700a904c82180c2029,31,0x208098014e00540160022802702a4049c05680bc017400cc06e81460264048809280d3015c0220043807800e604a00948139014e02b0059816b⟩, ⟨0x1b0a0a004001fe0b8054826410c061,30,0xac0114022a0334086010d008400dc01a003802e2032406500b9026405180910123024a034c0570088010e01e00b580b300e604a00948139⟩, ⟨0xd8505002000b8054826410c061,38,0x8f0111018a00d801d806300ba018401480a902a802a807f0172024e02c805680bc0174032805c803301ba05180990122024a034c0570088010e01e00b580b300e604a00948139⟩, ⟨0x6c2828010005c02a410c061,31,0x3c007300fe023c03c408880cd016c0208042015b0034006c0070173017203740a30132024a034c0570088010e01e00b580b300e604a00948139⟩, ⟨0x1bd6d6305c01e008603e818408202c,25,0x12f00fa01d0033003e011200e0021004501640490093012702580488049006c00f002cc09280d3015c04a00400096⟩, ⟨0xd8504001700a904c82180fa061,35,0x5b808c008d0220023001a008e007c01fc045004e02ea032406500ae017203740a301320258024803c00b300e604e40940129010002580b8016b020004140808174⟩, ⟨0xdb30a802e00a304001fc0e206a030810405a029,4,0x11800e401e8080⟩, ⟨0x6c282000b8054826410c061,46,0x5780b801e005bc073011e023003340888110006e00d00bb81500150029c0bb00c9019402e406e8146026404b409600920246049406980ae0110021c03c00b300e604a0094813901f202580b8016b020004140808174⟩, ⟨0x6f5b58c17008003e41e00e806c02e0152088043018408202c,7,0x2a00ba8150016602b8094012d⟩, ⟨0xdeb6e4c2e010007f83e41e00d806b83241700a905181c40c202d,13,0x3e011400dc02700cd014e03c4056012c0124048c09280d3⟩, ⟨0x361410005c02a410c061,40,0x21e047001a00e602ee03c005500fe02f405e404100840034006c0070178020a04040ba009601f205c006480ca015c02e406e8146026404b00490088010e01e00b580b300e604a00948139⟩, ⟨0xd4d684b37414008083e41d40e806002e01520a30440200058020,8,0x2c004300750038016c05940210045⟩, ⟨0x1bd6d4d092036c14008083fc1f20c005c0218100020,8,0x64034405380ea015802cc0570122⟩]
def os : List (Nat × Nat) := [(317,0x6f5f61410007f83e01e20b8054826410c061), (318,0x37afb0a08003e01e20b8054826410c061), (319,0x1bd7d8504001f00f105c02a410c061), (320,0x6f5f6141c807403801920c0054826410007d030814005a014), (321,0x1bd7d8503e01e00b8054826410c061), (322,0xdebec281f00f005c02a410c061), (323,0x6e4f5341b60d705002020ff07c03001700a304001e005a020), (324,0x1b93d4d684b3741b60da06b828010107c03001700a304001e005a020), (325,0x6f5f6140f805c02a410c061), (326,0x36140f805c02a410c061), (327,0x36141f80da06b828010007f83e41ee0f106002e01520a304c81840b202d), (328,0x37afb0acdd04001e20b8054826410c061), (329,0x46010107c83c81e20ea), (330,0xdebec281e20b8054826410c061), (331,0x1bd7d8566e81e20b80548218100061), (332,0xdebec2b3740f105c02a410c061), (333,0x6f5f6140f105c02a410c061), (334,0x36159bacc684001fe0f907403241700b504c81840b2055), (335,0x36159bacc685002000ff07c83c01d00e607203241800b8051826410007203801840b2029), (336,0x6a682000fd07c83a01b00b8054828c11002c), (337,0xdebec2b37410005c02a413208604001c00c2029), (338,0x6a6828010007f83e41b00c906002e01600a90518200052020), (339,0x1b0ad0966eb31a2590b805002000ff07c83c01920c005c02a414609904001c40c2059), (340,0x1a9ad0904001fc0f907503a01b00b8054828c11002c), (341,0x37afa9acdd09904900fe07c83241800b5054821810005001c00b4040008), (342,0x37afa9acdd04001fc0f9064830015209904302000a002d0148080030008), (343,0x6f5f6159ba12c84001700a904c8218100061), (344,0x1b0a0da06b82800ff07c83dc1800a304c81840b202d), (345,0x37afb0acdd04001700a904c8218100061), (346,0x35340f004302040c2041), (347,0x3535a120a002c4100019), (348,0xdebec2b37410005c02a410c061), (349,0xd4d68fb37598d0a003801800b8051826410007d02c80d0058020), (350,0x6a6b47d9bacc685001fe0f9070030017c0b8051826411008003e8164052020), (351,0x35340ff07802180f8070), (352,0xd4d08742800ff07c830017c0b80518200052020), (353,0x6a6b42414007f83e41c00c906002f81700a90518200052020), (354,0xd4d68fb37598d0a004041fe0f906483001700a90518264100020), (355,0x3535a1207603a01780b8054828c11002c), (356,0xd4d66e828010107f03e41e00c906002e015208604001c0052020), (357,0x6a6b42410107f03a81d00b8054828c11002c), (358,0x6a6b4242a013206a02e014008083e41920b8054828c10007103501900a0029), (359,0x6a6b3741700a004041fc0f907803241800b805482180c2029), (360,0x35359ba0b805002020f907803241800b8054826410c061), (361,0x68f849014008083fc1f20d506483001600a90518200082019), (362,0x6f5f6159ba05c02a410c061), (363,0x37afb0a05c02a410c061), (364,0xdeb6c283ec1b40d706602800f907b839818e0c005c028c132088030816407202d), (365,0xdeb6c283ec1b40d706602800f907b831c1800b804402180c202d), (366,0x36142090e403a01920a904c82000fa074038818408202d), (367,0x37adb0a10487201f20f707a832418e0a904c82180e206102c810405a028), (368,0x6c282000f105c02a410c061), (369,0x361414008003fc1700a904c82180c2029), (370,0x1b0a0a004001fe0b8054826410c061), (371,0xd8505002000b8054826410c061), (372,0x6c2828010005c02a410c061), (373,0x1bd6d6305c01e008603e818408202c), (374,0xd8504001700a904c82180fa061), (375,0xdb30a802e00a304001fc0e206a030810405a029), (376,0x6c282000b8054826410c061), (377,0x6f5b58c17008003e41e00e806c02e0152088043018408202c), (378,0xdeb6e4c2e010007f83e41e00d806b83241700a905181c40c202d), (379,0x361410005c02a410c061), (380,0xd4d684b37414008083e41d40e806002e01520a30440200058020), (381,0x1bd6d4d092036c14008083fc1f20c005c0218100020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 317 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x492a4111e28b2445a1d50cc854429213507a82e38b9bf8de66ea36f9b64d8e6c335d9abcd5c6ab3529a84d1e65c3289924c84636318188cc325fc2fb17d0ba25cc2e016b4b4a5a22cc1658b0453a29994bca5c52028d943894645621890007983691738a4842e211 else 0x78c3c59e1cf0076ab98daecd0b684b3fd9fccfc676321d902c7f63a3185896c3a61b303d7fabf25f8af0570cb825be2de56eab6d5972c9963eb165762b8d5c4ae156a2b3d598ac85602a91520a62516a72d3669a04ce263530a9834bca5d52e89724b325952a093a) else (if page<3 then 0xa66d2e68c743e9e74f167533949be4de66ed372957caaa5532a8952ca5a4f5261930497e4b725892bc93249724a923c91648122d915c89242f1eb8f4c78a3b91d68d645aa2c715d8ad451226b12c892c3f21b10a184e418e0bcfb17cbbe15f08f807b83dbde60f2a else (if page<4 then 0xc2260c305982bc0f6077037818c0be05b017809c03df5ef657a9bad5d52e67717b7b5bcadd16e7b665b2ad836b5b525a76d1d66cb29d93ac73638b16d8aac23610b06d78ab675b1ad6d6aeb455a1acd5652b25591ac8563ab1b522a8854169e94f1a74d37e9b54d2 else 0x1bbadd9eec775fba6db16d676a7b4ad8bec03563a88d3ee9e3447a22d0c685f42da14d096847421a0fd0768333fd9fccfbe7bf3dd9edcf5e7933b5989cafe5732b594dca4e52328193fc9f64f727993bc97e4bb25b92bc95640f2018eac5c626312b893))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6692 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6692 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6692 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6692 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 46, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6692 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 302) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6692 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6692) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg302 : ∀ k : Fin 3, 6743 ≤ seedRef (302+k.val) ∧ seedRef (302+k.val) < 6804 ∧ seedMask (302+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (302+k.val)-6743) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 302 ≤ i) (hi : i < 305) : 6743 ≤ seedRef (i) ∧ seedRef (i) < 6804 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-6743) := by
  have h := origin2Pg302 ⟨i-302,by omega⟩
  rw [show 302+(i-302)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6743 ≤ i) (hi : i < 6804) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-6743) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6743+(i-6743)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-6743) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg305 : ∀ k : Fin 1, 6804 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 6859 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (305+k.val)-6804) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 306) : 6804 ≤ seedRef (i) ∧ seedRef (i) < 6859 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-6804) := by
  have h := origin3Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6804 ≤ i) (hi : i < 6859) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-6804) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 6804+(i-6804)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-6804) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg306 : ∀ k : Fin 1, 6859 ≤ seedRef (306+k.val) ∧ seedRef (306+k.val) < 6921 ∧ seedMask (306+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (306+k.val)-6859) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 306 ≤ i) (hi : i < 307) : 6859 ≤ seedRef (i) ∧ seedRef (i) < 6921 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-6859) := by
  have h := origin4Pg306 ⟨i-306,by omega⟩
  rw [show 306+(i-306)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6859 ≤ i) (hi : i < 6921) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-6859) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 6859+(i-6859)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-6859) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg307 : ∀ k : Fin 2, 6921 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 6990 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (307+k.val)-6921) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 309) : 6921 ≤ seedRef (i) ∧ seedRef (i) < 6990 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (seedRef (i)-6921) := by
  have h := origin5Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6921 ≤ i) (hi : i < 6990) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh5) (i-6921) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 6921+(i-6921)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt5 (i-6921) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg309 : ∀ k : Fin 3, 6990 ≤ seedRef (309+k.val) ∧ seedRef (309+k.val) < 7047 ∧ seedMask (309+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (309+k.val)-6990) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 309 ≤ i) (hi : i < 312) : 6990 ≤ seedRef (i) ∧ seedRef (i) < 7047 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (seedRef (i)-6990) := by
  have h := origin6Pg309 ⟨i-309,by omega⟩
  rw [show 309+(i-309)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6990 ≤ i) (hi : i < 7047) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh6) (i-6990) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 6990+(i-6990)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt6 (i-6990) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg312 : ∀ k : Fin 5, 7047 ≤ seedRef (312+k.val) ∧ seedRef (312+k.val) < 7099 ∧ seedMask (312+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (312+k.val)-7047) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 312 ≤ i) (hi : i < 317) : 7047 ≤ seedRef (i) ∧ seedRef (i) < 7099 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7) (seedRef (i)-7047) := by
  have h := origin7Pg312 ⟨i-312,by omega⟩
  rw [show 312+(i-312)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7047 ≤ i) (hi : i < 7099) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh7) (i-7047) := by
  simpa only [show 7047+(i-7047)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt7 (i-7047) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7099, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs306 : i < 306
  · by_cases hs302 : i < 302
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs305 : i < 305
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
  · by_cases hs309 : i < 309
    · by_cases hs307 : i < 307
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
    · by_cases hs312 : i < 312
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
theorem osLen : os.length = 65 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 1, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<65) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<65) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State8]
  by_cases h : i<7099
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7099 < 65 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7099) hj
    change Sat f (wantedMask (i-7099))
    rw [q]
    exact outGood f good _ hj
