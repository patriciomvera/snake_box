import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xa3009002800c004, 0x198e009002800c004, 0x1a00ce0580280124076004, 0x28806402a013008a004, 0xe005, 0x358c12807883341600aa0520264110068033812408e0380148090010005, 0xb401a005, 0x11401a005, 0x41204401680a4028005, 0x1a806402a005, 0x11402a005, 0x5200ca06102480a4032005, 0x1a80a404a005, 0x12400d404a005, 0x11404a005, 0x2a009401c409203801a80a404c005, 0x3535a40cf308641aa09904a8110052005, 0x26812408a005, 0x32812408a005, 0x5200d0065028012408c005, 0x29006802b8134092005, 0x29006802c0134092005, 0x2900680308154092005, 0x5200f20680328184092005, 0x35342a009602b00d6005, 0x28c06602b013808e006, 0xbc01e007, 0x11c01e007, 0x9c02e007, 0x5200ce06102480a4032007, 0x1ac6d09096435c12e07882a814c06b024811c04c007, 0x1b80a404e007, 0x11c04e007, 0xea0330190076007, 0x27812408e007, 0x2b812408e007, 0x33812408e007, 0x6d9b3d00ea03501980c8007, 0x36cd9e80a403a810c06a03401840ae04901d0048014008, 0x8200a00300100038018008, 0x8440a00300100038018008, 0x8540a00300100038018008, 0x6f5c0a00300100038018008, 0x6f5b53414809403c419e0b004301940c20490148098032008, 0x9401a00700300148098048008, 0x9401c40ce03801b80a4048008, 0x1bd707c03c01cc0e403c01c40c806102c0124052008, 0x5200d00610248118088008, 0x5200d00580280124088008, 0x5200d0055028012408c008, 0x5200d006102c012408c008, 0x5200d005802a8134092008, 0x5200d006502c0134092008, 0x5200d006102b813c092008, 0xd4d05200d005702a8140092008, 0x198e0248048014009, 0x29006803281600ae05002480a402400a, 0x361400b, 0x6f5c0c205c01e007402800c, 0xcdd00b403c00d, 0x11a00d, 0x342412e05701ac04c00e, 0xbc03e00f, 0x11e00f, 0x3614013, 0x5580ec05e02b814808c016, 0xcc03601700a004c8250110018, 0xcc03601700a004c8258110018, 0x19bacc686601ae0d505c0264110018, 0xcf306601b00b805b82d4110018, 0x492018, 0x1bd6dc983c01c007103401980c806102480e8044019, 0x1bd605180e4052019, 0x37afb0a06c03201700a90430184052019, 0x308164092019, 0x5801c007d03a8184092019, 0x920132019, 0xcdd663413801c, 0xcdd663413c01e, 0x34241ac060821805801f, 0x679813801f, 0x50010004101f00f0070020, 0x9644202050b803c01c007103501a00ca06102c0140074020, 0x12c84a41e00e003881a80d00650308160074020, 0xb003800fe079030815c0a0020, 0xb0038010006102e01600a0020, 0xb003800fa06102f01600a0020, 0x1a9acdd0184074021, 0xcdd02180c2021, 0x3f01f00e406a0330190074022, 0x3534023, 0x1a80b4052025, 0x3280d4052025, 0x19408a025, 0x1b40ca025, 0x8340ec06e034019c08c026, 0x1b80bc052027, 0x19c08e027, 0xc405a029, 0x5480e4062029, 0xdebea6b3740f1070033c18c0b005502981400880308138062029, 0x1c4062029, 0x35340c105f82f4062029, 0x35359ba0a0030010003a01c00dc06a029, 0x1c80dc06a029, 0x2080e406a029, 0x3c80e406a029, 0x2080e406e029, 0x3c80e406e029, 0xdeb83c01cc0e405181e40d00640308124070029, 0x3c8104072029, 0xdeb0a802e010005c028c1000710338140080029, 0x2900790308124088029, 0x290079030812408c029, 0x5200f20650308154092029, 0x290067030815c092029, 0x15008440f20710338184092029, 0x348194092029, 0x34819c092029, 0x36cc0a303501a4092029, 0x1bd6dc985e02e00f807802a40e206803281600a0029, 0x15005c010007f038819c0a0029, 0x1b0a06c03201700a904c02180c2029, 0xc805181e40d2029, 0x960152029, 0xd4d06b01d80b0055029011802c, 0x6a6815802c, 0xb803c00fe071032814009202d, 0x3881b40ca02d, 0x3e81c40da02d, 0x4520f007303381820af055029811c02e, 0x6b81dc0af055029811c02e, 0x34241ae07f828c13e02e, 0x684815c02e, 0x6a6815c02e, 0xd4d07002000b805000fc06e02f, 0x3881bc0ce02f, 0x3f81c40de02f, 0xb803c0100071034019409a030, 0x82031, 0x6d01e80b805a828c128034, 0x6a683680f906a828c132034, 0x347c1b406a83041700b20568290132034, 0xd1f08841f80f805e02e0146034, 0xd4d6900168034, 0x4ca034, 0x3e810407a035, 0x3e81e40ea035, 0xd4d690016c036, 0x34241ae051810407e037, 0x3f81dc0ce037, 0x2f007903981a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x35341f40ea07002000f807203601aa0cd06203041700a904c823c08003a, 0x1a9a0e004001fa0a904e826408003a, 0x1a9a0e004001f20be050026408003a, 0xdb367a01d408603501980c803a, 0x6a6b37603a, 0x6a6b47e03a, 0x1a9acdd81980c803b, 0xdc983e00f003b, 0xfa03b, 0xfe03b, 0x66e810c03b, 0x6f5810c03b, 0xcc6827813803b, 0xdc983f81f803b, 0x17a03d, 0x37261c006082f01700a003f01f00f0040, 0xd4d030010c040, 0x7002000c105a8274132040, 0x10007e83341820b8056828c140040, 0x7002000c105f02e0140040, 0xd4d679838010007f82e015a040, 0x13207002000c105f02e016a040, 0x1bd6dc982040c2041, 0x7083040c2041, 0x924182041, 0x328154092045, 0x3a81740aa045, 0x1b40ca045, 0x18a045, 0x3b817c0ae047, 0x18e047, 0x6a68190048, 0x1840a2049, 0x3081640aa049, 0x3c81840b2049, 0x2c4152049, 0xdeb033010c04c, 0x7301e20dc066831015a04c, 0x6b1819804c, 0x5c01e008003e81c40d004d, 0xe703b81bc0d0067831811c04e, 0x6b1819c04e, 0x5c01e008003881a00ce04f, 0x3f81c40de04f, 0x96419e04f, 0x5c01e008003881b80d0050, 0x5480a8053, 0x1b0a06c82640ac054, 0x6c281a8054, 0x3e81e40ea055, 0x1aa055, 0xdeb035810c056, 0x6c281ac056, 0x600218100058, 0x1b2059, 0x1ba05d, 0x1fc0de05f, 0x4b217003e81c40ca061, 0xdeb6e4c2e00f003881b00d0061, 0x1bd6dc982040e2061, 0x4081f40f2061, 0x4081fc0f2061, 0x1bd6dc983e0102061, 0xdebe6e84620e0068028011c061, 0x9241c2061, 0x1b6605181a80cc064, 0x1f00f003c01c00cc064, 0x6cd81c8064, 0x366e0f807301e00d4066, 0x3f81c40de067, 0x1b6407503981c806a, 0xfa06b, 0xfe06b, 0x3727a9a07c83a415206b, 0x37ac06b, 0x1da06d, 0x684835c0a304701fc0e206f, 0x1fc0ee06f, 0x1de06f, 0xdeb03c010c070, 0x7c83c41d80d0054828c132070, 0x7c02000f107703a01a0070, 0xa801e2071, 0x1ea075, 0x1b9307c01f80f8078, 0x1bd607c03981c8078, 0x6d9c1f0078, 0xdeb03f8146079, 0x1f2079, 0xdeb6e4c0fc07c, 0xde06e4c1f807c, 0xdeb6e4c1fc07e, 0x1fe07f, 0xcc60248114086, 0x6a68144086, 0x1b6708083e4182086, 0xdb303501a2086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x3724086, 0x8a41a00b00500238118088, 0x8b41a00b00500238118088, 0x3b01a00cd05e02c015a0aa052028011c088, 0x12406601b00b8050026412c088, 0xcf309203300d805c026412c088, 0x6a01d00b805802a4146088, 0xd403a01700b00548298148088, 0x2a4132089, 0x353408b, 0x11e08d, 0x33415a08d, 0x2bc13e08f, 0x33c13e08f, 0x33c15e08f, 0x3534093, 0x7501e80dc06c0354188094, 0x6a8274132095, 0x6a82d4132095, 0x5b827c132097, 0x28413a099, 0x28413e099, 0x36c0c105b828c13e099, 0xd4d66e8142099, 0x36c0f906b82dc146099, 0x1f808003fc1f20f106b82e0152099, 0x7083641aa099, 0x7c83641aa099, 0x7083641ae099, 0xcdd663413c09c, 0x679813c09c, 0x6082f416a09d, 0x7e830417a09d, 0x37417a09d, 0x6e835419a09d, 0x7f830417e09f, 0xd4d03041460a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1660a3, 0x36c0ff07c830416e0a3, 0x1e60a3, 0x6f5b47e0a3, 0x7c83c41d20a9, 0x7883b419a0ad, 0x7f830417e0af, 0x3e80fc07c03d41c80b4, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x4921c008003041780b8, 0x7e01fe0f907783a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3fc1ee0bf, 0x8083fc1e20c1, 0x37adb6508083e41e40c1, 0x8083f41f20c1, 0x7a01f00f007483981c80c8, 0x34419e0cd, 0x3c41a20cd, 0x3c41a20cf, 0x7f837c1ae0cf, 0x7f83c41de0cf, 0x7e83e41ea0d5, 0x22c07f03f01e40ea, 0x3f41ea0ed, 0x1bd6dc984041f20f1, 0xdeb6e4c1fc0fc, 0x1fe0fd, 0x41a129, 0x422129, 0x432129, 0x37ae12d, 0x37ae12f, 0x418141, 0x420141, 0x432141, 0x41a145, 0x41a147, 0x408149, 0x41a149, 0x422149, 0x42a149, 0x430149, 0x37ae149, 0x40a153, 0x40a157, 0x420161, 0x37ae161, 0x418171, 0x422171, 0x428171, 0x430171, 0x420179, 0x428179, 0x430179, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4621a9, 0x4381ad, 0x4421ad, 0x43a1af, 0x4521af, 0x4581af, 0x4421b5, 0x43a1b7, 0x4461c1, 0x4601cd, 0x4521cf, 0x4421d5, 0x4521e9, 0x4461f1, 0x4421f5, 0x4601f9, 0x542259, 0x353598f, 0x37ad9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x37adb67, 0x37adbc1, 0x353421d07c03041700a304c80a404e007, 0x37ae0f007303901900b80380190074038, 0x6f5f6140d806402e01520860340184070029, 0x37afb0a06c03201700a904301a40c2029, 0xd85663433014806c02e0132088034018409203a01c80a4030007, 0x35359e60cc835417009904301e4072029, 0xd4d06601b00d505c026411008603c80e4052018, 0x37afb0a07883601700a904c82180d006102480e4052018]
def ts : List Step := [⟨0xd4d08b03801b607c82a413208601d00e406a029,17,0x9b026e047009f8114024e0250055006800d2060007e812801f005f00bf009f⟩, ⟨0x37afac611487001f20cd05a82c013208804301a80c8050024811c08003a0180080010007,24,0x15603e408e010b01fe00f009c80c300540274011001b004803f40be817f0300045404f017c02fc027c0550181⟩, ⟨0x37afb0a0cc83c01900b8054826410c06803080e8072029,50,0x16031c01ac04a0116016603000670030006600d801880bb01940234048018d01c604e0082017102e005d40b4016f02c805880b0016302c203f80c000fb01f003f005e8037007201000bd00ba017204180a9806300ae02780c08182⟩, ⟨0x37afb0a06c03201700a90430184074029,37,0x94022201a008d8090021e04400650016000001080818189031e05f008a817e013c027c0200039030003e007b810d020e04180a980460318061c0c4004900f402e40c08182⟩, ⟨0x6a683801b607c82e013208601d80e406a029,20,0x23c02980538114024e02a40910094015401a003480fe030003e007b810d020e028805180f2⟩, ⟨0x66381d406803201600a004901d8048014004,3,0x840010001⟩, ⟨0x331c14807501a00c205502480ec02400a,7,0x580c900b3006002ec01b80ba⟩, ⟨0xd4d06641e00d506402e015209904300ec072029,19,0x2340c88138020805c40b8017502d005bc0b1016002c6058407d80f801f802f405c8106⟩, ⟨0x1a9a0cc03601aa0b804c822010c03b01c80d4052018,16,0x14c043c08880420204048804a00aa00d001a40c000f801ee04340838046⟩, ⟨0x1bd7d8503601900b805482180c2029,29,0xa60224044c0210110012006540ca00ca032606400c60187031001240a98040007206000bd00fd01ee043408380b903020608083007a⟩, ⟨0xdeb6c283320f106c03541700a904c82180c204901c00d4052007,65,0x9a0116030801600be027804f409d805c0068030c0128022004802e005b00cd00e201c0013014502a0057004c009301fa05f40bf8180006e00e4020017a014a01dc072018302e805dc0b0817302e2058807980f6026a03c40c28160019e02f007780fc01f60360095010402d0058c05e810601fc03e00c08182⟩, ⟨0x6f5b61419907883601aa0b8054826410c06102480e0052007,58,0x14015c0034026004200ed00760188028011b011801f808e8110011c023c0480197030003dc08681070246049801b8039008005e805d005802f601dc072018302f805f8094816f02c205b40a180f1019e02f007780fc01f60360095010402d0058c07c0181030402f408300fe⟩, ⟨0xdeb6b184900f807882c0132088043018409203801a80a4010005,28,0xa02f806d8015002e01c40a2815002b80260049800d0246049403b80e40306036005e00f301ec03c407780fc01f603e00c080fe⟩, ⟨0x6f5b6142480cc83c41b00d505c02a41320860308124070029,64,0x2960144043815e015e025004c012101080450076811b011804740540110011e02400488199000006600c000f7021a041c01b8039008005e802c011502f601dc072018302fc04a40b7816102da05c00b0017102c4050c09a80cf0178036007f00f101de04a8082016802c602f408300fc01f603e00c08182⟩, ⟨0x1bd6cc7028c10007d03c81840aa04901c00a402400a,14,0x1200db000201c800b007102a0057004c00cb00ee03900c180bc⟩, ⟨0x1bd6d8506641e20d805c02a41320860308124070029,70,0x400b60012009c087012d012000f808f80ab021e0214027011c000c04b0090806600fc02b405700b202600118000019a033003280cd813501e6033c0a180f6017803c407780d8025404100b8816802ee05d00b1016302c203f80c000fb01f803dc0868107017a00dc01c804002f402e80830058022a05ec0be017e025203e00c08182⟩, ⟨0xdb36c2b37419806c0354170099044021810007d03c81a80d006102480e8070018,25,0x9802ba024c0a88090004c04400670042008803f407b810d020e05f40bf8180006e00e4020017a022a06040c100bc⟩, ⟨0x1bd6d6308441e20b004301e40c20490148064010007,16,0x56030c012802200400074038814502a003f40be817f030006040c180e4⟩, ⟨0x4200e004001f40f20680308124070019,5,0x98009605700ab00bc⟩, ⟨0xdeb6c283300f807883601aa0b805802641100860308124070029,38,0x280be01b60044009000e000001c4038019e028a05400cf80da0098067407980f601e203bc06c00fe01f603f00918125006e00e4020017a02f6029403b80e401f006040c10183⟩, ⟨0x1bd6d8503c41b00d505c02a41320860308124070029,58,0xa5805102a4024804a80b0004c027004a00ce026804bc08b80f4028404f80990133011a05e00b8816c02de05a40b3816502cc04140a0812a034003f807e8123024805f40bf8180017a00dc01c804002f404180c200a500b004540bd807701c8060c0bf012901f006040c1019c⟩, ⟨0x37adb93cc703e01cc0e405181840aa04901c00a402400a,6,0x7980f6033603c407780d8⟩, ⟨0xdeb6c281e20d805c02a41320860308124070029,34,0xa10140026204c8075817802ec05a40b3810501d4050409501a201f403280d080ec01fc010001c817a01f603f0091812401f006040c100bd02f201f00830183⟩, ⟨0x8a41f00f007303901900b805802a4146088,4,0x27004100ba8168⟩, ⟨0x6c281f00d806a83201700a90430184070029,36,0x8e034c03a0159033e0368026019d02c6069007980f601e203bc02d00fb01f802f40bc807c020c05ec052807701c803e00c180d501d2068c03d00b9030206080cb00fe⟩, ⟨0x2820f004001f40e2068032015008a004,6,0x60800302b205300a50149⟩, ⟨0x684835c14005182000fa04101c00dc06a020,3,0x1440490095⟩, ⟨0x6f5b5342a00e004001fe0b805182000e2068033814008003801a80a404c008,11,0xb002d814400fc0560057006f02f805f80948065⟩, ⟨0xdeb6d975342a00e006b82900ff07c83c01700a304001f40e2064030815009203a01c00dc06a029010002000e004,17,0x13600ce06a00d381a6005e009006d8128017405ec03b80e4030605f8094801f⟩, ⟨0x37adb93db2ea684b21c00d705201fe0f907802e0146071030815009203a01c00dc06a029010002000e004,15,0xb00a2015801a601700d480f301ec05e403b80e40306019406a801f⟩, ⟨0xa8010007f03881a00ce05002480dc052007,7,0x17c0ac009600f2037c012001f⟩, ⟨0x1bd6d8509643801b60d706b02900f907802e016009904301840a804901c00d4052004,51,0x42003e80e601ca01fc06380d402b60518016005c004a06ac07a81aa003e025008b00cd004c048c092817d02fe060001b80ba02f2029402c017b01c003f407e00fb00ee03900c1817e025203e003280d501d203f8000817a0302060801c8040⟩, ⟨0x6f5b5341ac0b803c016008604001f40da068,11,0x42403e807e017c02040608123024a03e007480e5⟩, ⟨0x37adac60cc85c01e00b004301a00c2050,21,0x10c010c030c0730089018a03cc0d680c701a805f809480f80302035407480fe02d605840b68163⟩, ⟨0x34259bacc688543580c1057823c10c0500180080010005,6,0x278006009c00a4085003f⟩, ⟨0x6f5b6142590cc83e41e00d505c02c01320860308124070029,68,0x32004c063009d010400b400601af010c01800338094022c0010066800f035800980a5814d0288053c0ad015b02b006b8046817102e005b40b7816b02c405800b1816101fa03f007b810d020e0490092817d02fe060001b8039008005e805d0179014a01600bd807701c8060c0bf012901f006040c1006501aa03a407f00cc⟩, ⟨0x6d9b3d02590a403c01d40e003881a80d006102480e80700290100064010007,11,0xb0029805d004a008000e8065006002e8019004a⟩, ⟨0xdeb6c284b21980a403e41e00d505c02641100860308124070029,51,0x5100ac002c00de018406d800e001600000d880b2026c00c801800cf01b401280260044019a009807b810d020e04a00be817f030000dc01c804002f402e80bc80a500b005ec07000fd01f803ec03b80e401f006040c1018300ca035407480fe⟩, ⟨0x6f5b58c17007802c010c08003781b40d0067,18,0xb6008302d404300d68086018603cc04400c401be03f8092012501f0060407480e8⟩, ⟨0xdeb6a684b21700ab04a01f20f0058026410c06f03401980c205201c00a4010007,37,0x17002d40458066807d0128010408480e701a4007c00e002000fc03cc01600be0100034c02f008a004a03f4091812501f005f40bf81800306039003280d501ca035007480fe⟩, ⟨0x36140d806a83201700a90430184070029,58,0x2900da009401300210010016a000004e81b40366031c06a00c802b405540aa014602a005440a70152036406c00d280cc01fa05f40bf8180017a00dc01c804002f402e803e0106014a016008a817b00ee03900c1817c02fc04a407c00d501d2068c03d00b9030206080cb00fe⟩, ⟨0x6d9b31c14805181a80d006102a812402400a,10,0x6d8024016600040180016006200dc05d00bb⟩, ⟨0x1b0a06c03201700a90430184070029,57,0xac016201f807a00be00a40200069808a013a06cc06380d402b405400a8814e036c04d806781a2017603280da80d500ca03a40d180fe008000e40bd012802fa05fc0c000bd017401f00c200a500b004540bd807a01c003f407e00fb00ee039007c00b9030206080c18196⟩, ⟨0xdeb6a683320f106a82e01600a904c8218072029,13,0x12a020803bc0b4018a02c603ec07e010602f805f809480f8⟩, ⟨0xdeb6a681e20d806a82e01600a904c8218072029,19,0x2500888068023602400878110008601080dc018001ee04340838106022a05ec02400f8⟩, ⟨0xdeb6a681f00f106c02e01100860308160072029,25,0x17102c402bc022812e01280240048813500dc01b003500f1019e03bc06c00fe030003ec07e017c02fc04a402400f8⟩, ⟨0xdeb6c281e20d805c02a41320860308124072029,30,0xa10140026204c8075817802ec05a40b3810501d4050409501ba017603e806501b901d803f8091812401f006040c100bd02f201f00830183⟩, ⟨0xd4d67981b00d505c026411008603c80e4052018,2,0xc5818a⟩, ⟨0x353419907c835415209904300e8072029,10,0xc6808d02e205c00b7816402c405800b080f8⟩, ⟨0x37ada9a06c03541700a904c8218072029,27,0x2500888068023602400878110008601080de80ef0378060007d80fc01ee04340838106014a04540bd817c02fc04a402400f8⟩, ⟨0xd8503601900b805482180c2029,59,0x2b0058807e01e802f809b00520100034c0450078013a06cc06380d402ba05680a80151029c033c0db00bb019406f806a80e90376018c0db807701c0045402c00a501c805ec0c18184032c01e807f0040007205e807e80fb01f804a007c017d02fe060005e80ba017206040c1007c⟩, ⟨0x37afb3707c03981c006a03401980c806102c015c0a004701d00e0044020,10,0x5b809900ac035802c8054012e03780ab815f⟩, ⟨0xdebecdf53598d15003e01e20e6070035419e0cd06202c01540a6052026411006803301900c205802b814009c04c02380e807002900a0030010005,22,0x1d004d015004800688101017e04ac00c01c002e4036401f802a00c8045402b809e00b4051c05c013b⟩, ⟨0x37afb0a15003e01e20e006a82c013208804301a00c205802b8124070029,34,0x5000a403820300003800a0028000006180dd004602d801a8038006400c007d80fc01ee043408381230248049407c0037007201000bd0181030402e80398153⟩, ⟨0x6a681f00c804301a40cc029,15,0x3b807100e1013a03c0050807500f603f807e80f802fa05fc0c000b9⟩, ⟨0x1bd7d850a801b20d506402c01320880430184070029,24,0x5c037003681c20070070c03980c90230046406600fb01f003f001b8039008005e805d00b9030206080680153⟩, ⟨0xdeb838010007903401840b00550280114070020,5,0xb4013001540ab815f⟩, ⟨0x37afb3707c03981c006a03401980c806102c01540a004501d00e0044020,7,0x16406b00d7038a025c06f015f⟩, ⟨0xdebec284b20f807883a81cc0e406c82c01540a604c82200d006102a8124070029,44,0x20004300b7003d003c071801e002a00c8030c09d011a0044006c0120020022a05f806e80c0019c000402b809e013e02e00598033006c00580c980320060016801b8039008005e80c08182017403400a40153⟩, ⟨0x35340f806402180d2029,3,0x70c03b00b9⟩, ⟨0x37afb0a12c83e01b20c805c02c01320880430184070029,27,0xb803681860166071c0c98030039003f407d80fc0248049407c0037007201000bd00ba017206040c100d002a603280e20179⟩]
def os : List (Nat × Nat) := [(397,0xd4d08b03801b607c82a413208601d00e406a029), (398,0x37afac611487001f20cd05a82c013208804301a80c8050024811c08003a0180080010007), (399,0x37afb0a0cc83c01900b8054826410c06803080e8072029), (400,0x37afb0a06c03201700a90430184074029), (401,0x6a683801b607c82e013208601d80e406a029), (402,0x66381d406803201600a004901d8048014004), (403,0x331c14807501a00c205502480ec02400a), (404,0xd4d06641e00d506402e015209904300ec072029), (405,0x1a9a0cc03601aa0b804c822010c03b01c80d4052018), (406,0x1bd7d8503601900b805482180c2029), (407,0xdeb6c283320f106c03541700a904c82180c204901c00d4052007), (408,0x6f5b61419907883601aa0b8054826410c06102480e0052007), (409,0xdeb6b184900f807882c0132088043018409203801a80a4010005), (410,0x6f5b6142480cc83c41b00d505c02a41320860308124070029), (411,0x1bd6cc7028c10007d03c81840aa04901c00a402400a), (412,0x1bd6d8506641e20d805c02a41320860308124070029), (413,0xdb36c2b37419806c0354170099044021810007d03c81a80d006102480e8070018), (414,0x1bd6d6308441e20b004301e40c20490148064010007), (415,0x4200e004001f40f20680308124070019), (416,0xdeb6c283300f807883601aa0b805802641100860308124070029), (417,0x1bd6d8503c41b00d505c02a41320860308124070029), (418,0x37adb93cc703e01cc0e405181840aa04901c00a402400a), (419,0xdeb6c281e20d805c02a41320860308124070029), (420,0x8a41f00f007303901900b805802a4146088), (421,0x6c281f00d806a83201700a90430184070029), (422,0x2820f004001f40e2068032015008a004), (423,0x684835c14005182000fa04101c00dc06a020), (424,0x6f5b5342a00e004001fe0b805182000e2068033814008003801a80a404c008), (425,0xdeb6d975342a00e006b82900ff07c83c01700a304001f40e2064030815009203a01c00dc06a029010002000e004), (426,0x37adb93db2ea684b21c00d705201fe0f907802e0146071030815009203a01c00dc06a029010002000e004), (427,0xa8010007f03881a00ce05002480dc052007), (428,0x1bd6d8509643801b60d706b02900f907802e016009904301840a804901c00d4052004), (429,0x6f5b5341ac0b803c016008604001f40da068), (430,0x37adac60cc85c01e00b004301a00c2050), (431,0x34259bacc688543580c1057823c10c0500180080010005), (432,0x6f5b6142590cc83e41e00d505c02c01320860308124070029), (433,0x6d9b3d02590a403c01d40e003881a80d006102480e80700290100064010007), (434,0xdeb6c284b21980a403e41e00d505c02641100860308124070029), (435,0x6f5b58c17007802c010c08003781b40d0067), (436,0xdeb6a684b21700ab04a01f20f0058026410c06f03401980c205201c00a4010007), (437,0x36140d806a83201700a90430184070029), (438,0x6d9b31c14805181a80d006102a812402400a), (439,0x1b0a06c03201700a90430184070029), (440,0xdeb6a683320f106a82e01600a904c8218072029), (441,0xdeb6a681e20d806a82e01600a904c8218072029), (442,0xdeb6a681f00f106c02e01100860308160072029), (443,0xdeb6c281e20d805c02a41320860308124072029), (444,0xd4d67981b00d505c026411008603c80e4052018), (445,0x353419907c835415209904300e8072029), (446,0x37ada9a06c03541700a904c8218072029), (447,0xd8503601900b805482180c2029), (448,0x37afb3707c03981c006a03401980c806102c015c0a004701d00e0044020), (449,0xdebecdf53598d15003e01e20e6070035419e0cd06202c01540a6052026411006803301900c205802b814009c04c02380e807002900a0030010005), (450,0x37afb0a15003e01e20e006a82c013208804301a00c205802b8124070029), (451,0x6a681f00c804301a40cc029), (452,0x1bd7d850a801b20d506402c01320880430184070029), (453,0xdeb838010007903401840b00550280114070020), (454,0x37afb3707c03981c006a03401980c806102c01540a004501d00e0044020), (455,0xdebec284b20f807883a81cc0e406c82c01540a604c82200d006102a8124070029), (456,0x35340f806402180d2029), (457,0x37afb0a12c83e01b20c805c02c01320880430184070029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 397 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1ef0ebc7243791ae8c946202fc1660af05742b715a8ab45562a314f0a384f227212f883441620a10407f03f01ef0f707b43d61e20ee876c3a61cf0e3071432e1790b4858c2b41580aa852829011707903a41ce0df05b827812c08e04001fc0b003201600a0006002 else (if page<2 then 0x4d325c92ac92548723e91e28ed46f23711b68d846aa3511a28cf463228112c88c445a21110688144021f50f887a43c215cfe87d43e79ee8f707a43cf1dc8e927283861bc4dde6eb36a1b4cd7c69b34199d8c606172f59794b2a5852b914e8a3c51d28b94388da3ef else 0x7273851bc8dbc6db36b5b4cd8f6c5b5d9ae6d706aeb4fda18d0b671b3899a8cc165ab29d942c7462d30f1874c36618b0c185cc125f92fc5782b965ca2e4d6c2b605aeacd165cb1f5802bc95c4ae156aab25590aa15312959484a40519a8b5458a24508a8413969c9)) else (if page<5 then (if page<4 then 0x9ae4abe5552a99544a9653d29693d49864bf25892bc93249724992048ae44920d8eb45fa2d51568a9c54229914489e44ea27312c880c3aa1a50a6850c26e11508883cc1e20ed06382f3ef9f78fb17cbbe11f00f7e7bebdbdebef4c7883bf1ddaee576c3b25cfce63 else 0xc055ea6f15786bc1ddd2ee174cb84dc22e0d6f1b665b2ad8f6b6b5adabad1b66fb2f5902b5b5abad25686b3558eac6d57ea9152da95d4aaa51511a885426a11507a74d3869b54d1a67d33a943463a30d12a87d421a0dd0667df3d79e2ce926f53799bb4dd66cd35d) else (if page<6 then 0xd08e84341fa0ed0668233fd9efcefe76b3939a4ccd665b2eb95fcad65472a194dca4651f28193ec9ee4f327792ec96e4b325792ac8be45b22b914c8164072018ffc75639f1978bfc55e2ab1538a8c53e29714389bc4be25712986bc32615b0a9853c18e0c303f817 else 0x1a56d2ae947487a3dd1d68bb44da23d11685b429a12))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6692 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6692 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 5, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6692 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 389) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6692 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6692) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.u60Bank67641) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg389 : ∀ k : Fin 8, 6692 ≤ seedRef (389+k.val) ∧ seedRef (389+k.val) < 6743 ∧ seedMask (389+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (389+k.val)-6692) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 389 ≤ i) (hi : i < 397) : 6692 ≤ seedRef (i) ∧ seedRef (i) < 6743 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-6692) := by
  have h := origin1Pg389 ⟨i-389,by omega⟩
  rw [show 389+(i-389)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6692 ≤ i) (hi : i < 6743) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-6692) := by
  simpa only [show 6692+(i-6692)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-6692) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6743, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs389 : i < 389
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 61 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 61, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<61) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<61) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.u25State2]
  by_cases h : i<6743
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6743 < 61 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6743) hj
    change Sat f (wantedMask (i-6743))
    rw [q]
    exact outGood f good _ hj
