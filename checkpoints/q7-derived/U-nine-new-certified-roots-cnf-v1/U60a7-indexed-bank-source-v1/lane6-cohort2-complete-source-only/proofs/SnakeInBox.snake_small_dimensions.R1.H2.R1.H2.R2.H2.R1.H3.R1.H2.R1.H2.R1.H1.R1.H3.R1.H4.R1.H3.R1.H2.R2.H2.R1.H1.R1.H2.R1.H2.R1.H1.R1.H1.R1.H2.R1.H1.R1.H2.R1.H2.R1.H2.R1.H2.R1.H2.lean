import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x198e009002800c004, 0x28806402a013008a004, 0xe005, 0x6f5c5400650248050018005, 0x7401a005, 0xb401a005, 0x1a807402a005, 0x3280a404a005, 0x9401a00ca03801800a404c005, 0x342812c05600ec052005, 0x5200ca0580280124052005, 0x5200d0065028012408c005, 0x2900680308154092005, 0x5200f20680328184092005, 0x28c06602b013808e006, 0x6f5c0a002f0100030010007, 0xdeb821808c02600b0038010007, 0x11c01e007, 0x13c01e007, 0x3380a404e007, 0x11c04e007, 0xea0330190076007, 0x27812408e007, 0x2b812408e007, 0x33812408e007, 0x6d9b3d00ea03501980c8007, 0x6f5c0a00300100038018008, 0xdebe6e810c0500208038018008, 0x6f5c0a002f010007c018008, 0x9401a00700300148098048008, 0x5200d00610248118088008, 0x5200d00580280124088008, 0x5200d006102c012408c008, 0x198e0248048014009, 0x361400b, 0x4b015803c01680a804800c, 0x1e00d, 0xf403a00d, 0xcdd00b403c00d, 0x1680ac04a00d, 0x1e80b404a00d, 0x5680b404a00d, 0x1e20d1051812405200d, 0x6200d, 0x684b3741ac060828c09a00d, 0x11a00d, 0x4b815c03e01780a804c00e, 0x13c03e00f, 0x11e00f, 0x3614013, 0x12a015, 0xfc03e017, 0xcc03601700a004c8250110018, 0xcc03541700a004c8258110018, 0x19bacc686601ae0d505c0264110018, 0x7c83c41b00a90518264128018, 0x1a9acdd00e803c01c, 0xcdd663413801c, 0xcdd663413c01e, 0x4b815c06e01780a804c01f, 0x34241ac060821805801f, 0x3f80fc05e01f, 0x13e01f, 0x34241ae0a0030014604101e00dc06a020, 0x50010004101f00f0070020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x1a9acdd0184074021, 0x41a07203501980c8022, 0x42807203501980c8022, 0x3534023, 0xc405a029, 0x35340c105f82f4062029, 0xb802a410007103601940a0029, 0x960152029, 0xd4d06b01d80b0055029011802c, 0x6a6815802c, 0x4ba02c, 0x2080f406a02d, 0x34241ae077028c11c02e, 0x684835c0be055029811c02e, 0x684815c02e, 0x6a6815c02e, 0x82031, 0xd4d690016c036, 0x6a682800c00388184078038, 0x2f007903981a00b0038, 0x1a9a0e004001fa0a904e826408003a, 0x6a6b37603a, 0x6a6b47e03a, 0x7a03b, 0x198d0e004001820b8056828008003b, 0xdb283c00e003b, 0xdc983e00f003b, 0xcc6827813803b, 0x1b9308083e418203b, 0x33cc03b, 0x17a03d, 0x1b930e003c41820bc05c02800f0040, 0xd4d030010c040, 0x7002000c105a8274132040, 0x36ce1c007903c41820b805782b4140040, 0x7002000c105f02e0140040, 0x6a68180040, 0x4081c40c2041, 0x4081e40c2041, 0x1b9307c02040c2041, 0x18a045, 0x6a68190048, 0x1840a2049, 0x3081640ae049, 0x3c81840b2049, 0x2c4152049, 0x7301e20dc066831015a04c, 0x6b1819804c, 0x2dc07e03801bc0cc04e, 0x6b1819c04e, 0x6c281a8054, 0x1aa055, 0x6c281ac056, 0x600218100058, 0x6cd81c8064, 0xce065, 0x358da14cf386b01600aa05201c40da065, 0x6d90146065, 0x366e0f807301e00d4066, 0xa801e2071, 0x1b9308083c4182078, 0xcc60248114086, 0x6a68144086, 0x6a681ca086, 0x6a681ce086, 0x6a681d6086, 0x3724086, 0x8a41a00b00500238118088, 0x6a01d00b805802a4146088, 0xd403a01700b00548298148088, 0x2a4132089, 0x353408b, 0x9703580bc05682a814808c, 0x2fc13e08f, 0x33c13e08f, 0x33c15e08f, 0x3534093, 0x88c1fa0dc056828013a094, 0x7501e80dc06c0354188094, 0x6a8274132095, 0x6b827c132097, 0x28413e099, 0xd4d66e8142099, 0x36c0f906b82dc146099, 0x679813c09c, 0x4b81ac06082b414609d, 0x6e835419a09d, 0x7e83741aa09d, 0x37c0fe06002fc16c09e, 0xd4d03041460a1, 0x14a0a3, 0x14e0a3, 0x1560a3, 0x1e60a3, 0x7c83c41d20a9, 0x7883b419a0ad, 0x7883bc19e0af, 0x3e80fc07c03d41c80b4, 0x3fc1de0bf, 0x8083f41f20c1, 0x7a01f00f007483981c80c8, 0x22c07f03f01e40ea, 0x37ae129, 0x43212b, 0x37ae12d, 0x37ae12f, 0x37ae141, 0x42a145, 0x430147, 0x37ae149, 0x41816f, 0x37ae171, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x4521a9, 0x4581a9, 0x4421ad, 0x4581ad, 0x4521af, 0x4421b5, 0x43a1b7, 0x43a1bf, 0x4461c1, 0x45a1cd, 0x4421d5, 0x4521e9, 0x4421f5, 0x542259, 0x353598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3615ac7, 0x6b01780ad055029011802c, 0x1b0a06c03201700a904c02180c2029, 0x9500ac04e00f, 0x1ac6d09096435c12e07882a814c06b024811c04c007, 0x37afb0a06c03201700a90430184052019, 0x6e4f53598d078835c1aa0b805802a414c0a404c81e00d6018, 0x6f5f6140f106c02e015209904301a00c204901c00a4030005, 0x6a683680f906a828c132034, 0x1bd7d8503601900b805482180d006403080e0052005]
def ts : List Step := [⟨0x37afa9a116088c37c1ae0d603e41aa0b6054827413209404301a00ca056028011c07403801a80c005202000f8030010005,37,0x4e0046024002b80d10078026805300aa013602a005780a5001c0140027802f006000680040084013c027c0500081015202ac001007a000e032802c809500b0030401f001c⟩, ⟨0x37afa9a116088c37c1ae0d603e41aa0b6054826410c06803281580a004901d00e006a0290100030010005,20,0x78018c023805301b000e401c00060064000c040008f01140318025000b016001600650059⟩, ⟨0x1bd7d4d03c01ae0d506402e015209904301a00ca05602800e80700290100060010005,46,0x1f806700c202600458039009801340020005005a036402a009601ac029c04380bf0180031005e80b9017c02ec05c00b6016802dc05a80360194016002c80cc0104020c040008f0114027404f808100e001b004480ad⟩, ⟨0x358d98d0cc85c02000c105c02b41540a905202800e20650308124076029,14,0x34004900b601ec06080bb016c02d406580cc019a01c00368060⟩, ⟨0x6e4f58d98d0b805002580f006c035c1aa0b8054828c132078032818409203b01c00a4030005,20,0xbc02480498034006a036c02f809c00aa0174004805c00b4032c06600cd013a027c044807c⟩, ⟨0xdebec281b00c805c02a410c06803080e0052005,31,0x368021805801b801dc037000d0014035c06a8075001802140408080011e022801080220062031c036806c019a033806800ab015a02c005900d3⟩, ⟨0xdebed9f5359ba0e003c41700a004301400520200070030010007,10,0x32804c00c6011c029001b0034003c0500081⟩, ⟨0x37afb0a07883541700a904c82180d006403081600920380148080030004,63,0x1a403c00670058037800080ae008a015803e80190142034804380c1017a02e405d80b6016e02d401b00950194016002c8077002a004400b80180028008000f80460108020c040008f0114027804f80810192032c0660070004201b40250089015802c00598000018e00880188079010403340670076⟩, ⟨0xd63684835c0f105180b801e007,7,0x28c03a004f002400c002900cd⟩, ⟨0x6e4f5341c007883041700a003c0100062029,4,0x900198031007f⟩, ⟨0x1bd7d63684b3741c00d703c41700a004301e00a00290100030010007,9,0x6301c2006c00d00e0001e021404080cd⟩, ⟨0x35341f40ea07002000f807203601aa0cd06203041700a904c823c08003a,14,0x4880a40132015c0320092012e0230033009500b003200650059⟩, ⟨0x35341ac07883341600ad055029004a00d,4,0x9600a4051002d⟩, ⟨0xdc9eb183e81d40e006b02800f807883901b00d506203041700b0054828c13208f03c0184074038012808002e00d,17,0x3300800098014004c01c801a80718072005801fc04e809f00b0032802c80cd⟩, ⟨0x37afb37d6303c41b00d706a82e015209904301e00d006102480e80700290100060010007,54,0x1c0033004a0108020806a00ce03940430010003a00a8016802400560388035801e0026006003e80a1010e030405e80b9018a02ec06180b6016e02d401b00950194016002c8082010601b404480a9015a02c006a0070013c02740408080011e02280668085⟩, ⟨0x37afb0a07883601aa0b8054826410c06803201840920380148080030004,34,0x1a8093012802e002f00ba0124022001b80a100ba039803b806f00dc037c0428080011e022804e809e010201c001080890000031c011003100f2020806680ce⟩, ⟨0x37afac60cc83c41a00cd05c02a414008804301a00c8058028012408e0380148080010007,63,0x1cc01e803b005c009c028803a0098023804680e40162021800e8044005a00ac02b00de00fa006405080d2010e030405e80b9017602d805b80b5008c020c040008f0114027404f009f0102032406580cc00e002a405600b300fc03180250079010400500088074002c01600650059002a006004200cd⟩, ⟨0x6a681e20dc06683101780aa052023009802c,5,0xc2017801c4067804c⟩]
def os : List (Nat × Nat) := [(216,0x37afa9a116088c37c1ae0d603e41aa0b6054827413209404301a00ca056028011c07403801a80c005202000f8030010005), (217,0x37afa9a116088c37c1ae0d603e41aa0b6054826410c06803281580a004901d00e006a0290100030010005), (218,0x1bd7d4d03c01ae0d506402e015209904301a00ca05602800e80700290100060010005), (219,0x358d98d0cc85c02000c105c02b41540a905202800e20650308124076029), (220,0x6e4f58d98d0b805002580f006c035c1aa0b8054828c132078032818409203b01c00a4030005), (221,0xdebec281b00c805c02a410c06803080e0052005), (222,0xdebed9f5359ba0e003c41700a004301400520200070030010007), (223,0x37afb0a07883541700a904c82180d006403081600920380148080030004), (224,0xd63684835c0f105180b801e007), (225,0x6e4f5341c007883041700a003c0100062029), (226,0x1bd7d63684b3741c00d703c41700a004301e00a00290100030010007), (227,0x35341f40ea07002000f807203601aa0cd06203041700a904c823c08003a), (228,0x35341ac07883341600ad055029004a00d), (229,0xdc9eb183e81d40e006b02800f807883901b00d506203041700b0054828c13208f03c0184074038012808002e00d), (230,0x37afb37d6303c41b00d706a82e015209904301e00d006102480e80700290100060010007), (231,0x37afb0a07883601aa0b8054826410c06803201840920380148080030004), (232,0x37afac60cc83c41a00cd05c02a414008804301a00c8058028012408e0380148080010007), (233,0x6a681e20dc06683101780aa052023009802c)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 216 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<4 then (if page<2 then (if page<1 then 0x3a61ca8e2c7133881c14d7c6a62c395f0ae856d267129887642a1fe0f3c7843bc1da8eb875a3ab1d50e9c7483a01bb0d4861c2ef1730b8456624d123890c45c225112088c44221810a07f83fa1ef0f4074034419c0c7054029011a08582ac11808a03c80bc052003 else 0x9944bea3a31ce8e246ee373077832c17e0a2fb97bfbd01e52eb9748ba3dd06e7c725b76dba4dd06df3699b30d866bb35cda88d2d68cb4359fecfa6653315984cc162bb079810be05912ba55d0acf56528f945ca2b507a77534092447d2044fea7f33d39d74eb2754) else (if page<3 then 0xd28692f483a3cd1ce8c345fa1fd0f6877439a1bd0467d33d599cccae63b31395ccaae53b2918fbc1edfeafc377fbb25d42e6569eb46da06d01652b14d892c41616b02574ab975c0ac9d546a73531a96d446a1750aa60d2da92b46ba3551327353959ca4e4e703365 else 0xfc37e07ef3f73fb07d6fe7ff38f6d6c2f613b07d836c17609b03d7eebbf5a1abad4aea1b4cda5e)) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6937 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6937 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6937 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 15, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6937 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 207) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6937 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (i)-0) := by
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
    · have h := origin0Pg192 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6937) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State20) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited20 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited19 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Pg207 : ∀ k : Fin 3, 7887 ≤ seedRef (207+k.val) ∧ seedRef (207+k.val) < 8005 ∧ seedMask (207+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh19) (seedRef (207+k.val)-7887) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Eq (i : Nat) (hl : 207 ≤ i) (hi : i < 210) : 7887 ≤ seedRef (i) ∧ seedRef (i) < 8005 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh19) (seedRef (i)-7887) := by
  have h := origin19Pg207 ⟨i-207,by omega⟩
  rw [show 207+(i-207)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin19Lift (i : Nat) (hl : 7887 ≤ i) (hi : i < 8005) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State20) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh19) (i-7887) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited20 i (by omega)]
  simpa only [show 7887+(i-7887)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt19 (i-7887) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin20Pg210 : ∀ k : Fin 6, 8005 ≤ seedRef (210+k.val) ∧ seedRef (210+k.val) < 8071 ∧ seedMask (210+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh20) (seedRef (210+k.val)-8005) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh20]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin20Eq (i : Nat) (hl : 210 ≤ i) (hi : i < 216) : 8005 ≤ seedRef (i) ∧ seedRef (i) < 8071 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh20) (seedRef (i)-8005) := by
  have h := origin20Pg210 ⟨i-210,by omega⟩
  rw [show 210+(i-210)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin20Lift (i : Nat) (hl : 8005 ≤ i) (hi : i < 8071) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State20) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh20) (i-8005) := by
  simpa only [show 8005+(i-8005)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt20 (i-8005) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<8071, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State20) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs207 : i < 207
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs210 : i < 210
    · obtain ⟨lo,hi,eq⟩ := origin19Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin19Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin20Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin20Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 18 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh21) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 18, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh21]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<18) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<18) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State21]
  by_cases h : i<8071
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-8071 < 18 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-8071) hj
    change Sat f (wantedMask (i-8071))
    rw [q]
    exact outGood f good _ hj
